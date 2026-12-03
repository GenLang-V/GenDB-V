//! The general path: no assumption on row order or key layout (a partitioned hash join).
//!
//! 1. Orders (`OrdSelTask`, one task per range of orders rows): an order qualifies when it is dated before `$2` and
//!    its customer is in the segment (`CustSet`); one bit per orders row. Without any qualifying order the answer has
//!    no group and the lineitem rows are not read.
//! 2. The orders map (`keymap::km_build_bits`: partition tasks, then one build task per partition): `o_orderkey` of
//!    every qualifying order to its row, with a filter per partition.
//! 3. Lineitem (`ProbeTask`, several tasks per worker over consecutive ranges of lineitem rows): every row shipped
//!    after `$2` probes the map; a hit is listed under its order's partition (`PartHits`) as the order's slot and the
//!    row's value, with the hit rows as a ghost sequence.
//! 4. Groups (`AggTask`, one task per partition): the sums of the partition's lists of all lineitem tasks; the slots
//!    with hits are the groups; the task returns only their top 10 (`topk::Top`) and the groups as ghost sequences.
//! 5. The partitions' top 10s are combined (`combine::Comb`, `part_combine`): a group outside its partition's full
//!    top 10 sorts no earlier than that top's last entry, so the best such last entry is a witness that ten
//!    candidates sort no later than every group that is not a candidate.
//! Every check that fails (a probe without an answer, a value beyond `VMAX`, more groups than a `u32` index holds)
//! makes the path answer `None`; the caller then takes the serial path. Each task allocates the buffers it fills.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::numeric::abs;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::link::expr::i128_max;
use crate::agent::tables::*;
use crate::agent::normal_form::*;
use crate::agent::runs::*;
use crate::agent::scan::*;
use crate::agent::walk::*;
use crate::agent::topk::*;
use crate::agent::combine::{Comb, cand_ok, comb_inv, comb_new, comb_add, dominated, wit_ok, fast_ok, lemma_comb_final, abs_capped};
use crate::agent::plan::{split_at, lemma_split};
use crate::agent::common::keymap::*;
use crate::agent::common::bits::*;
use crate::agent::common::fresh::*;
use crate::agent::common::tz::{tz64, tz_table_array};

verus! {

/// Orders row `j` qualifies.
pub open spec fn ord_sel(sv: StoresView, seg: Seq<u8>, dl: int) -> spec_fn(int) -> bool {
    |j: int| order_ok(sv, seg, dl, j)
}

/// The orders map: `o_orderkey` of the qualifying orders.
pub open spec fn omap_ok(tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>, dl: int) -> bool {
    &&& shape_ok(sh) && tabs.len() == sh.np && ok(sv).len() == n_o(sv)
    &&& forall|p: int| 0 <= p < sh.np ==> table_ok(#[trigger] tabs[p]@, p, sh.np as int, sh.len as int, ok(sv), ord_sel(sv, seg, dl), sh.seed)
    &&& forall|p: int| 0 <= p < sh.np ==> table_complete(#[trigger] tabs[p]@, p, sh.np as int, ok(sv), ord_sel(sv, seg, dl), ok(sv).len() as int, sh.seed)
}

/// The orders row of slot `s` of partition `p`.
pub open spec fn slot_row(tabs: Seq<Vec<(i64, usize)>>, p: int, s: int) -> int {
    row_of(tabs[p]@, s)
}

/// The partition of orders row `j`.
pub open spec fn part_of_row(sv: StoresView, sh: KmShape, j: int) -> int {
    part_of(mix(ok(sv)[j], sh.seed), sh.np as int)
}

/// Two used slots of the orders map with the same row are the same slot.
proof fn lemma_slot_injective(tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>, dl: int,
    p1: int, s1: int, p2: int, s2: int)
    requires
        omap_ok(tabs, sh, sv, seg, dl),
        0 <= p1 < sh.np, 0 <= s1 < sh.len, used(tabs[p1]@, s1),
        0 <= p2 < sh.np, 0 <= s2 < sh.len, used(tabs[p2]@, s2),
        slot_row(tabs, p1, s1) == slot_row(tabs, p2, s2),
    ensures p1 == p2, s1 == s2,
{
    assert(table_ok(tabs[p1]@, p1, sh.np as int, sh.len as int, ok(sv), ord_sel(sv, seg, dl), sh.seed));
    assert(table_ok(tabs[p2]@, p2, sh.np as int, sh.len as int, ok(sv), ord_sel(sv, seg, dl), sh.seed));
    assert(used(tabs[p1]@, s1) && used(tabs[p2]@, s2));
    assert(tabs[p1]@[s1].0 == tabs[p2]@[s2].0);
    assert(p1 == p2);
    if s1 != s2 {
        assert(tabs[p1]@[s1].0 != tabs[p1]@[s2].0);
    }
}

/// The row of a used slot of partition `p` is a qualifying order of partition `p`.
proof fn lemma_slot_part(tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>, dl: int, p: int, s: int)
    requires omap_ok(tabs, sh, sv, seg, dl), 0 <= p < sh.np, 0 <= s < sh.len, used(tabs[p]@, s),
    ensures
        0 <= slot_row(tabs, p, s) < n_o(sv),
        order_ok(sv, seg, dl, slot_row(tabs, p, s)),
        part_of_row(sv, sh, slot_row(tabs, p, s)) == p,
{
    assert(table_ok(tabs[p]@, p, sh.np as int, sh.len as int, ok(sv), ord_sel(sv, seg, dl), sh.seed));
    assert(ord_sel(sv, seg, dl)(row_of(tabs[p]@, s)));
}

/// No hit of order `j` in rows `lo..hi` when the order has no hit count there: its quantities are zero.
pub proof fn lemma_count_zero(sv: StoresView, seg: Seq<u8>, dl: int, j: int, lo: int, hi: int)
    requires order_count(sv, seg, dl, j, lo, hi) == 0,
    ensures order_abs(sv, seg, dl, j, lo, hi) == 0, order_sum(sv, seg, dl, j, lo, hi) == 0,
    decreases hi - lo,
{
    if hi > lo {
        assert(order_count(sv, seg, dl, j, lo, hi - 1) == 0);
        lemma_count_zero(sv, seg, dl, j, lo, hi - 1);
        assert(!line_hit(sv, seg, dl, hi - 1, j));
    }
}

// ------------------------------------------------------------------------------------------------ 1. orders

/// One orders task: the qualification bits of the rows of words `w_lo..w_hi` (rows `64 w_lo .. min(64 w_hi, no)`),
/// built by the task, and whether any of them is set.
pub struct OrdSelTask {
    pub cols: ScanCols,
    pub cs: Arc<CustSet>,
    pub w_lo: usize,
    pub w_hi: usize,
    pub sv: Ghost<StoresView>,
    pub seg: Ghost<Seq<u8>>,
    pub dl: Ghost<int>,
}

/// The words `w_lo..w_hi` of the qualification bits.
pub open spec fn ord_words_ok(words: Seq<u64>, sv: StoresView, seg: Seq<u8>, dl: int, w_lo: int, w_hi: int) -> bool {
    &&& words.len() == w_hi - w_lo
    &&& forall|r: int| 64 * w_lo <= r < 64 * w_hi && r < n_o(sv) ==>
            #[trigger] bit(words[r / 64 - w_lo], (r % 64) as u64) == order_ok(sv, seg, dl, r)
}

/// No orders row of `lo..hi` qualifies.
pub open spec fn none_qualify(sv: StoresView, seg: Seq<u8>, dl: int, lo: int, hi: int) -> bool {
    forall|r: int| lo <= r < hi && r < n_o(sv) ==> !#[trigger] order_ok(sv, seg, dl, r)
}

/// One word: the rows `64 w .. min(64 w + 64, no)`; `None` when a customer probe gave no answer. First the mask of
/// the rows dated before `$2` (no branch on the dates), then the customer test of those rows only.
fn ord_word(c: ScanCols, cs: &CustSet, w: usize, table: &[u8; 64], Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>,
    Ghost(dl): Ghost<int>) -> (r: Option<u64>)
    requires scan_cols_ok(c, sv, seg, dl), cs_ok(*cs, sv, seg), 64 * w < c.no, table@.len() == 64,
    ensures r matches Some(word) ==> forall|u: u64| u < 64 && 64 * w + u < n_o(sv) ==> #[trigger] bit(word, u) == order_ok(sv, seg, dl, 64 * w + u),
    no_unwind
{
    let lo = 64 * w;
    let hi = if c.no - lo > 64 { lo + 64 } else { c.no };
    let mut dm: u64 = 0;
    let mut r = lo;
    proof {
        assert forall|u: u64| u < 64 implies !#[trigger] bit(0u64, u) by { lemma_bit_zero(u); }
    }
    while r < hi
        invariant
            scan_cols_ok(c, sv, seg, dl), lo == 64 * w, lo <= r <= hi <= c.no, hi <= lo + 64,
            forall|u: u64| u < 64 && lo + u < r ==> #[trigger] bit(dm, u) == (od(sv)[lo + u] < dl),
            forall|u: u64| u < 64 && lo + u >= r ==> !#[trigger] bit(dm, u),
        decreases hi - r,
    {
        let x: u64 = if c.odate[r] < c.dl { 1 } else { 0 };
        let t = (r - lo) as u64;
        let ghost d0 = dm;
        dm = dm | (x << t);
        proof {
            assert forall|u: u64| u < 64 implies #[trigger] bit(dm, u) == if u == t { x == 1 } else { bit(d0, u) } by {
                lemma_bit_set(d0, x, t, u);
            }
        }
        r = r + 1;
    }
    let mut word: u64 = 0;
    let mut y = dm;
    let ghost mut pos: int = 0;
    while y != 0
        invariant
            scan_cols_ok(c, sv, seg, dl), cs_ok(*cs, sv, seg), lo == 64 * w, hi <= c.no, hi <= lo + 64, lo < hi, table@.len() == 64,
            forall|u: u64| u < 64 && lo + u < hi ==> #[trigger] bit(dm, u) == (od(sv)[lo + u] < dl),
            forall|u: u64| u < 64 && lo + u >= hi ==> !#[trigger] bit(dm, u),
            0 <= pos <= 64,
            forall|u: u64| u < 64 ==> #[trigger] bit(y, u) == (bit(dm, u) && u >= pos),
            forall|u: u64| u < 64 && u < pos && lo + u < n_o(sv) ==> #[trigger] bit(word, u) == order_ok(sv, seg, dl, lo + u),
            forall|u: u64| u < 64 && u >= pos ==> !#[trigger] bit(word, u),
        decreases 64 - pos,
    {
        let t = tz64(y, table);
        proof {
            lemma_first_bit(y);
            assert(bit(y, t as u64));
            assert(t as int >= pos);
            assert(bit(dm, t as u64));
            assert(lo + t < hi);
        }
        let rr = lo + t as usize;
        let mut x: u64 = 0;
        proof { assert(cust_of(sv, oc(sv)[rr as int])); }
        match cs_lookup(cs, c.ocust[rr], Ghost(sv), Ghost(seg)) {
            Some(true) => { x = 1; },
            Some(false) => {},
            None => { return None; },
        }
        let ghost w0 = word;
        word = word | (x << (t as u64));
        let ghost y0 = y;
        y = y & (y - 1);
        proof {
            assert((x == 1) == order_ok(sv, seg, dl, rr as int));
            assert forall|u: u64| u < 64 implies #[trigger] bit(word, u) == if u == t as u64 { x == 1 } else { bit(w0, u) } by {
                lemma_bit_set(w0, x, t as u64, u);
            }
            assert(y0 - 1 == sub(y0, 1));
            assert forall|u: u64| u < 64 implies #[trigger] bit(y, u) == (bit(dm, u) && u >= t + 1) by {
                lemma_clear_lowest(y0, t as u64, u);
                if pos <= u < t {
                    assert(!bit(y0, u));
                }
            }
            assert forall|u: u64| u < 64 && u < t + 1 && lo + u < n_o(sv) implies #[trigger] bit(word, u) == order_ok(sv, seg, dl, lo + u) by {
                if u < pos {
                } else if u < t {
                    assert(!bit(y0, u));
                    assert(!bit(dm, u));
                    if lo + u < hi {
                        assert(!(od(sv)[lo + u] < dl));
                    }
                }
            }
            pos = t + 1;
        }
    }
    proof {
        assert forall|u: u64| u < 64 && 64 * w + u < n_o(sv) implies #[trigger] bit(word, u) == order_ok(sv, seg, dl, 64 * w + u) by {
            if u >= pos {
                lemma_bit_zero(u);
                assert(!bit(y, u));
                assert(!bit(dm, u));
                if lo + u < hi {
                    assert(!(od(sv)[lo + u] < dl));
                } else {
                    assert(hi == c.no);
                }
            }
        }
    }
    Some(word)
}

impl WorkerTask for OrdSelTask {
    type Output = (Vec<u64>, bool, bool, u64);

    open spec fn pre(&self) -> bool {
        &&& scan_cols_ok(self.cols, self.sv@, self.seg@, self.dl@)
        &&& cs_ok(*self.cs, self.sv@, self.seg@)
        &&& self.w_lo <= self.w_hi
        &&& 64 * self.w_hi <= self.cols.no + 63
    }

    open spec fn post(&self, out: (Vec<u64>, bool, bool, u64)) -> bool {
        &&& out.1 ==> ord_words_ok(out.0@, self.sv@, self.seg@, self.dl@, self.w_lo as int, self.w_hi as int)
        &&& out.1 && !out.2 ==> none_qualify(self.sv@, self.seg@, self.dl@, 64 * self.w_lo, 64 * self.w_hi)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.w_lo as u64, self.w_hi as u64)
    }

    fn run(self) -> (out: (Vec<u64>, bool, bool, u64)) {
        let c = self.cols;
        let cs: &CustSet = &*self.cs;
        let ghost (sv, seg, dl) = (self.sv@, self.seg@, self.dl@);
        let mut out: Vec<u64> = Vec::with_capacity(self.w_hi - self.w_lo);
        let mut any = false;
        let mut cnt: u64 = 0;
        let table = tz_table_array();
        let mut w = self.w_lo;
        while w < self.w_hi
            invariant
                scan_cols_ok(c, sv, seg, dl), cs_ok(*cs, sv, seg), self.w_lo <= w <= self.w_hi, 64 * self.w_hi <= c.no + 63,
                table@.len() == 64,
                out@.len() == w - self.w_lo,
                forall|r: int| 64 * self.w_lo <= r < 64 * w && r < n_o(sv) ==>
                    #[trigger] bit(out@[r / 64 - self.w_lo], (r % 64) as u64) == order_ok(sv, seg, dl, r),
                !any ==> none_qualify(sv, seg, dl, 64 * self.w_lo, 64 * w),
            decreases self.w_hi - w,
        {
            let word = match ord_word(c, cs, w, &table, Ghost(sv), Ghost(seg), Ghost(dl)) {
                Some(x) => x,
                None => { return (out, false, true, 0); },
            };
            let ghost out0 = out@;
            out.push(word);
            proof {
                assert forall|r: int| 64 * self.w_lo <= r < 64 * (w + 1) && r < n_o(sv) implies
                    #[trigger] bit(out@[r / 64 - self.w_lo], (r % 64) as u64) == order_ok(sv, seg, dl, r) by {
                    if r < 64 * w {
                        assert(out@[r / 64 - self.w_lo] == out0[r / 64 - self.w_lo]);
                    } else {
                        assert(r / 64 == w);
                        let u = (r - 64 * w) as u64;
                        assert(r % 64 == u);
                        assert(bit(word, u) == order_ok(sv, seg, dl, 64 * w + u));
                    }
                }
                if !any && word == 0 {
                    assert forall|r: int| 64 * self.w_lo <= r < 64 * (w + 1) && r < n_o(sv) implies
                        !#[trigger] order_ok(sv, seg, dl, r) by {
                        if r >= 64 * w {
                            assert(r / 64 == w);
                            let u = (r - 64 * w) as u64;
                            assert(r % 64 == u);
                            assert(bit(word, u) == order_ok(sv, seg, dl, 64 * w + u));
                            lemma_bit_zero(u);
                        }
                    }
                }
            }
            if word != 0 {
                any = true;
            }
            cnt = cnt.wrapping_add(crate::agent::plan::popc64(word));
            w = w + 1;
        }
        (out, true, any, cnt)
    }
}

/// The qualification bits of all orders rows, by tasks over consecutive word ranges, and whether any order
/// qualifies: `None` when a task failed.
fn ord_bits(c: ScanCols, cs: Arc<CustSet>, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>,
    Ghost(dl): Ghost<int>) -> (r: Result<Option<(Vec<u64>, bool, u64)>, WorkerFailure>)
    requires scan_cols_ok(c, sv, seg, dl), cs_ok(*cs, sv, seg), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some((bits, any, _))) ==> c.no <= 64 * bits@.len()
        && (forall|r: int| 0 <= r < c.no ==> #[trigger] word_bit(bits@, r) == order_ok(sv, seg, dl, r))
        && (!any ==> none_qualify(sv, seg, dl, 0, c.no as int)),
{
    let nw = c.no / 64 + if c.no % 64 != 0 { 1 } else { 0 };
    // up to 4 tasks per worker (balance), of 256 words (16K rows) at least
    let want = nw / 256 + 1;
    let workers = if want < 4 * workers { want } else { 4 * workers };
    let q = nw / workers;
    let rm = nw % workers;
    let mut tasks: Vec<OrdSelTask> = Vec::new();
    let mut w_lo: usize = 0;
    let mut k: usize = 0;
    while k < workers
        invariant
            scan_cols_ok(c, sv, seg, dl), cs_ok(*cs, sv, seg), 1 <= workers <= 4 * MAX_WORKERS, k <= workers,
            nw == c.no / 64 + if c.no % 64 != 0 { 1int } else { 0int }, q == nw / workers, rm == nw % workers,
            tasks@.len() == k,
            w_lo == split_at(nw as int, workers as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && tasks@[t].sv@ == sv && tasks@[t].seg@ == seg && tasks@[t].dl@ == dl
                && tasks@[t].w_lo == split_at(nw as int, workers as int, t)
                && tasks@[t].w_hi == split_at(nw as int, workers as int, t + 1),
        decreases workers - k,
    {
        proof { lemma_split(nw as int, workers as int, k as int); }
        let w_hi = w_lo + q + if k < rm { 1 } else { 0 };
        assert(64 * w_hi <= c.no + 63);
        let task = OrdSelTask { cols: c, cs: cs.clone(), w_lo, w_hi, sv: Ghost(sv), seg: Ghost(seg), dl: Ghost(dl) };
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
        assert forall|u: int| 0 <= u < workers implies {
            &&& (#[trigger] outs0[u]).1 ==> ord_words_ok(outs0[u].0@, sv, seg, dl,
                    split_at(nw as int, workers as int, u), split_at(nw as int, workers as int, u + 1))
            &&& outs0[u].1 && !outs0[u].2 ==> none_qualify(sv, seg, dl,
                    64 * split_at(nw as int, workers as int, u), 64 * split_at(nw as int, workers as int, u + 1))
        } by {
            assert(tasks0[u].post(outs0[u]));
        }
    }
    let mut outs = outs;
    let mut bits: Vec<u64> = Vec::with_capacity(nw);
    let mut any = false;
    let mut cnt: u64 = 0;
    let mut t: usize = 0;
    proof { lemma_split(nw as int, workers as int, 0); }
    while t < workers
        invariant
            scan_cols_ok(c, sv, seg, dl), 1 <= workers, t <= workers, outs0.len() == workers,
            nw == c.no / 64 + if c.no % 64 != 0 { 1int } else { 0int },
            outs@ == outs0.subrange(t as int, workers as int),
            bits@.len() == split_at(nw as int, workers as int, t as int),
            forall|u: int| 0 <= u < workers ==> {
                &&& (#[trigger] outs0[u]).1 ==> ord_words_ok(outs0[u].0@, sv, seg, dl,
                        split_at(nw as int, workers as int, u), split_at(nw as int, workers as int, u + 1))
                &&& outs0[u].1 && !outs0[u].2 ==> none_qualify(sv, seg, dl,
                        64 * split_at(nw as int, workers as int, u), 64 * split_at(nw as int, workers as int, u + 1))
            },
            forall|r: int| 0 <= r < 64 * split_at(nw as int, workers as int, t as int) && r < n_o(sv) ==>
                #[trigger] word_bit(bits@, r) == order_ok(sv, seg, dl, r),
            !any ==> none_qualify(sv, seg, dl, 0, 64 * split_at(nw as int, workers as int, t as int)),
        decreases workers - t,
    {
        proof { lemma_split(nw as int, workers as int, t as int); }
        let ghost (wl, wh) = (split_at(nw as int, workers as int, t as int), split_at(nw as int, workers as int, t + 1));
        let (mut w, ok, a, tc) = outs.remove(0);
        if !ok {
            return Ok(None);
        }
        assert((w@, ok, a) == (outs0[t as int].0@, outs0[t as int].1, outs0[t as int].2));
        cnt = cnt.wrapping_add(tc);
        let ghost bits0 = bits@;
        let ghost w0 = w@;
        assert(ord_words_ok(w0, sv, seg, dl, wl, wh));
        bits.append(&mut w);
        proof {
            assert(bits@ == bits0 + w0);
            assert forall|r: int| 0 <= r < 64 * wh && r < n_o(sv) implies #[trigger] word_bit(bits@, r) == order_ok(sv, seg, dl, r) by {
                if r < 64 * wl {
                    assert(word_bit(bits0, r) == order_ok(sv, seg, dl, r));
                    assert(r / 64 < wl);
                    assert(bits@[r / 64] == bits0[r / 64]);
                } else {
                    assert(r / 64 >= wl);
                    assert(bits@[r / 64] == w0[r / 64 - wl]);
                    assert(bit(w0[r / 64 - wl], (r % 64) as u64) == order_ok(sv, seg, dl, r));
                }
            }
            if !any && !a {
                assert forall|r: int| 0 <= r < 64 * wh && r < n_o(sv) implies !#[trigger] order_ok(sv, seg, dl, r) by {
                    if r >= 64 * wl {
                        assert(none_qualify(sv, seg, dl, 64 * wl, 64 * wh));
                    }
                }
            }
            assert(outs@ =~= outs0.subrange(t + 1, workers as int));
        }
        any = any || a;
        t = t + 1;
    }
    proof {
        lemma_split(nw as int, workers as int, (workers - 1) as int);
        assert(c.no <= 64 * nw);
        assert forall|r: int| 0 <= r < c.no implies #[trigger] word_bit(bits@, r) == order_ok(sv, seg, dl, r) by {
            assert(r < 64 * nw);
        }
    }
    Ok(Some((bits, any, cnt)))
}

// ------------------------------------------------------------------------------------------------ 2b. pre-filter

/// The pre-filter of a small set of qualifying orders: bit `o_orderkey & mask` is set for every qualifying order
/// (`mask + 1` bits, a power of two of at least 64). A clear bit proves a key absent without hashing it.
pub open spec fn pre_ok(pre: Seq<u64>, mask: u64, sv: StoresView, seg: Seq<u8>, dl: int) -> bool {
    &&& 64 * pre.len() == mask as int + 1
    &&& forall|j: int| 0 <= j < n_o(sv) && order_ok(sv, seg, dl, j) ==> #[trigger] word_bit(pre, ((ok(sv)[j] as u64) & mask) as int)
}

/// Setting bit `x` of a word array keeps every bit and sets `x`.
proof fn lemma_set_word_bit(pre0: Seq<u64>, pre1: Seq<u64>, x: int)
    requires 0 <= x < 64 * pre0.len(), pre1 == pre0.update(x / 64, pre0[x / 64] | (1u64 << ((x % 64) as u64))),
    ensures
        word_bit(pre1, x),
        forall|u: int| #[trigger] word_bit(pre0, u) ==> word_bit(pre1, u),
{
    let t = (x % 64) as u64;
    let a = pre0[x / 64];
    assert(((a | (1u64 << t)) >> t) & 1u64 == 1u64) by (bit_vector) requires t < 64;
    assert forall|u: int| #[trigger] word_bit(pre0, u) implies word_bit(pre1, u) by {
        if u / 64 == x / 64 {
            let v = (u % 64) as u64;
            assert(((a >> v) & 1u64 == 1u64 && t < 64 && v < 64) ==> (((a | (1u64 << t)) >> v) & 1u64 == 1u64)) by (bit_vector);
        }
    }
}

/// The trivial pre-filter: every bit set (it proves nothing absent).
fn pre_full(Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>, Ghost(dl): Ghost<int>) -> (r: (Vec<u64>, u64))
    ensures pre_ok(r.0@, r.1, sv, seg, dl),
{
    let mut v: Vec<u64> = Vec::new();
    v.push(0xffff_ffff_ffff_ffffu64);
    proof {
        assert forall|j: int| 0 <= j < n_o(sv) && order_ok(sv, seg, dl, j) implies #[trigger] word_bit(v@, ((ok(sv)[j] as u64) & 63u64) as int) by {
            let k = ok(sv)[j] as u64;
            let x = k & 63u64;
            assert(x < 64) by (bit_vector) requires x == (k & 63u64);
            assert((0xffff_ffff_ffff_ffffu64 >> x) & 1u64 == 1u64) by (bit_vector) requires x < 64;
            assert(v@[x as int / 64] == 0xffff_ffff_ffff_ffffu64);
            assert((x as int % 64) as u64 == x);
        }
    }
    (v, 63u64)
}

/// The pre-filter of the qualifying orders (`bits`) over `mask + 1` bits.
fn pre_build(c: ScanCols, bits: &Vec<u64>, mask: u64, Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>, Ghost(dl): Ghost<int>)
    -> (pre: Vec<u64>)
    requires
        scan_cols_ok(c, sv, seg, dl), c.no <= 64 * bits@.len(),
        forall|r: int| 0 <= r < c.no ==> #[trigger] word_bit(bits@, r) == order_ok(sv, seg, dl, r),
        mask >= 63, mask < 0x1_0000_0000, (mask as int + 1) % 64 == 0, 64 * bits@.len() <= usize::MAX,
    ensures pre_ok(pre@, mask, sv, seg, dl),
{
    proof {
        assert((mask >> 6u64) < 0x400_0000) by (bit_vector) requires mask < 0x1_0000_0000;
        assert((mask >> 6u64) as int == mask as int / 64) by (bit_vector);
    }
    let npre = ((mask >> 6u64) + 1) as usize;
    proof {
        let m = mask as int;
        assert(m % 64 == 63);
        assert(64 * (m / 64) == m - m % 64) by (nonlinear_arith);
        assert(64 * npre == mask as int + 1);
    }
    let mut pre: Vec<u64> = vec![0u64; npre];
    let table = tz_table_array();
    let nw = bits.len();
    let mut w: usize = 0;
    while w < nw
        invariant
            scan_cols_ok(c, sv, seg, dl), c.no <= 64 * bits@.len(), nw == bits@.len(), w <= nw, table@.len() == 64,
            64 * bits@.len() <= usize::MAX,
            forall|r: int| 0 <= r < c.no ==> #[trigger] word_bit(bits@, r) == order_ok(sv, seg, dl, r),
            pre@.len() == npre, 64 * npre == mask as int + 1,
            forall|r: int| 0 <= r < 64 * w && r < c.no && order_ok(sv, seg, dl, r) ==>
                #[trigger] word_bit(pre@, ((ok(sv)[r] as u64) & mask) as int),
        decreases nw - w,
    {
        let xw = bits[w];
        let mut y = xw;
        let ghost mut pos: int = 0;
        while y != 0
            invariant
                scan_cols_ok(c, sv, seg, dl), nw == bits@.len(), w < nw, table@.len() == 64, xw == bits@[w as int],
                64 * bits@.len() <= usize::MAX,
                forall|r: int| 0 <= r < c.no ==> #[trigger] word_bit(bits@, r) == order_ok(sv, seg, dl, r),
                pre@.len() == npre, 64 * npre == mask as int + 1, 0 <= pos <= 64,
                forall|u: u64| u < 64 ==> #[trigger] bit(y, u) == (bit(xw, u) && u >= pos),
                forall|r: int| 0 <= r < 64 * w + pos && r < c.no && order_ok(sv, seg, dl, r) ==>
                    #[trigger] word_bit(pre@, ((ok(sv)[r] as u64) & mask) as int),
            decreases 64 - pos,
        {
            let t = tz64(y, &table);
            proof {
                lemma_first_bit(y);
                assert(bit(y, t as u64));
                assert(t as int >= pos);
            }
            let r = 64 * w + t as usize;
            let ghost y0 = y;
            y = y & (y - 1);
            proof {
                assert(y0 - 1 == sub(y0, 1));
                assert forall|u: u64| u < 64 implies #[trigger] bit(y, u) == (bit(xw, u) && u >= t + 1) by {
                    lemma_clear_lowest(y0, t as u64, u);
                    if pos <= u < t {
                        assert(!bit(y0, u));
                    }
                }
                // the rows between pos and t do not qualify
                assert forall|rr: int| 64 * w + pos <= rr < 64 * w + t && rr < c.no implies !#[trigger] order_ok(sv, seg, dl, rr) by {
                    let u = (rr - 64 * w) as u64;
                    assert(!bit(y0, u));
                    assert((rr / 64) == w as int);
                    assert((rr % 64) == u as int);
                    if order_ok(sv, seg, dl, rr) {
                        assert(word_bit(bits@, rr));
                        assert(bit(xw, u));
                    }
                }
            }
            if r < c.no {
                let kk = c.okey[r] as u64;
                let x = kk & mask;
                let ghost pre0 = pre@;
                proof {
                    assert(x <= mask) by (bit_vector) requires x == (kk & mask);
                    assert((x >> 6u64) as int == x as int / 64) by (bit_vector);
                    assert((x & 63u64) as int == x as int % 64) by (bit_vector);
                }
                let k = (x >> 6u64) as usize;
                let old_word = pre[k];
                pre.set(k, old_word | (1u64 << (x & 63u64)));
                proof {
                    lemma_set_word_bit(pre0, pre@, x as int);
                    assert forall|rr: int| 0 <= rr < 64 * w + t + 1 && rr < c.no && order_ok(sv, seg, dl, rr) implies
                        #[trigger] word_bit(pre@, ((ok(sv)[rr] as u64) & mask) as int) by {
                        if rr < 64 * w + pos {
                            assert(word_bit(pre0, ((ok(sv)[rr] as u64) & mask) as int));
                        } else if rr == r {
                        }
                    }
                }
            } else {
                proof {
                    assert forall|rr: int| 0 <= rr < 64 * w + t + 1 && rr < c.no && order_ok(sv, seg, dl, rr) implies
                        #[trigger] word_bit(pre@, ((ok(sv)[rr] as u64) & mask) as int) by {
                    }
                }
            }
            proof {
                pos = t + 1;
            }
        }
        proof {
            assert forall|rr: int| 0 <= rr < 64 * (w + 1) && rr < c.no && order_ok(sv, seg, dl, rr) implies
                #[trigger] word_bit(pre@, ((ok(sv)[rr] as u64) & mask) as int) by {
                if rr >= 64 * w + pos {
                    let u = (rr - 64 * w) as u64;
                    lemma_bit_zero(u);
                    assert(!bit(y, u));
                    assert((rr / 64) == w as int);
                    assert((rr % 64) == u as int);
                    assert(word_bit(bits@, rr));
                }
            }
        }
        w = w + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < n_o(sv) && order_ok(sv, seg, dl, j) implies #[trigger] word_bit(pre@, ((ok(sv)[j] as u64) & mask) as int) by {
            assert(j < 64 * nw);
        }
    }
    pre
}

/// The pre-filter of a set of `cnt` qualifying orders: about 64 bits per order (a key of the set fails the test with
/// probability about 1/64) when the set is small enough for the filter to stay in the first cache levels; otherwise
/// the trivial filter (`false`: not used).
fn pre_for(c: ScanCols, bits: &Vec<u64>, cnt: u64, Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>, Ghost(dl): Ghost<int>)
    -> (r: (Vec<u64>, u64, bool))
    requires
        scan_cols_ok(c, sv, seg, dl), c.no <= 64 * bits@.len(), 64 * bits@.len() <= usize::MAX,
        forall|rr: int| 0 <= rr < c.no ==> #[trigger] word_bit(bits@, rr) == order_ok(sv, seg, dl, rr),
    ensures pre_ok(r.0@, r.1, sv, seg, dl),
{
    if cnt > PRE_MAX_KEYS {
        let (v, m) = pre_full(Ghost(sv), Ghost(seg), Ghost(dl));
        return (v, m, false);
    }
    // the least power of two of at least 64 bits per key and 4096 bits
    let mut b: u64 = 4096;
    while b < 64 * cnt
        invariant b >= 4096, b <= 0x8000_0000, cnt <= PRE_MAX_KEYS, (b as int) % 64 == 0,
        decreases 0x8000_0000 - b,
    {
        b = 2 * b;
    }
    let pre = pre_build(c, bits, b - 1, Ghost(sv), Ghost(seg), Ghost(dl));
    (pre, b - 1, true)
}

/// The largest set of qualifying orders that gets a pre-filter (64 bits per key: 128 KB).
pub const PRE_MAX_KEYS: u64 = 16384;

// ------------------------------------------------------------------------------------------------ 3. lineitem

/// The hits of one partition `p` among a task's rows: entry `k` is row `rows[k]`, hitting the order of slot `hs[k]` of
/// partition `p` with value `hv[k]`.
pub struct PartHits {
    pub hs: Vec<usize>,
    pub hv: Vec<i128>,
    pub rows: Ghost<Seq<int>>,
}

/// The number of entries of a list.
pub open spec fn plen(l: PartHits) -> int {
    l.rows@.len() as int
}

/// The hits of partition `p` among rows `lo..hi`: in row order, each a hit of its slot's order with its value, and
/// every hit row of an order of the partition listed.
pub open spec fn part_hits_ok(l: PartHits, p: int, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>, dl: int,
    lo: int, hi: int) -> bool
{
    &&& l.hs@.len() == plen(l) && l.hv@.len() == plen(l)
    &&& plen(l) <= hi - lo
    &&& forall|k: int| 0 <= k < plen(l) ==> lo <= #[trigger] l.rows@[k] < hi
    &&& forall|k1: int, k2: int| 0 <= k1 < k2 < plen(l) ==> l.rows@[k1] < l.rows@[k2]
    &&& forall|k: int| 0 <= k < plen(l) ==> {
            &&& #[trigger] l.hs@[k] < sh.len
            &&& used(tabs[p]@, l.hs@[k] as int)
            &&& line_hit(sv, seg, dl, l.rows@[k], slot_row(tabs, p, l.hs@[k] as int))
            &&& l.hv@[k] as int == line_value(sv, l.rows@[k])
            &&& -VWIDE <= l.hv@[k] <= VWIDE
        }
    &&& forall|i: int, j: int| lo <= i < hi && 0 <= j < n_o(sv) && #[trigger] line_hit(sv, seg, dl, i, j)
            && part_of_row(sv, sh, j) == p ==> exists|k: int| 0 <= k < plen(l) && l.rows@[k] == i
}

/// One lineitem task's hits, one list per partition.
pub struct HitOut {
    pub parts: Vec<PartHits>,
    pub ok: bool,
}

pub open spec fn hits_ok(o: HitOut, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>, dl: int, lo: int, hi: int)
    -> bool
{
    &&& o.parts@.len() == sh.np
    &&& forall|p: int| 0 <= p < sh.np ==> part_hits_ok(#[trigger] o.parts@[p], p, tabs, sh, sv, seg, dl, lo, hi)
}

/// The pre-filter bit of `key` as 0 or 1: 0 proves that no qualifying order has it.
#[inline(always)]
fn pre_bit(pre: &Vec<u64>, mask: u64, key: i64) -> (r: usize)
    requires 64 * pre@.len() == mask as int + 1,
    ensures r <= 1, r == 0 ==> !word_bit(pre@, ((key as u64) & mask) as int),
    no_unwind
{
    let x = (key as u64) & mask;
    let pl = pre.len();
    proof {
        assert(x <= mask) by (bit_vector) requires x == ((key as u64) & mask);
        assert((x as int) / 64 <= (mask as int) / 64) by (nonlinear_arith) requires x <= mask;
        assert((mask as int) / 64 == pre@.len() - 1) by (nonlinear_arith) requires 64 * pre@.len() == mask as int + 1;
        assert((x >> 6u64) as int == x as int / 64) by (bit_vector);
        assert(x as int / 64 < pre@.len());
        assert(pl as int == pre@.len());
        assert(((x >> 6u64) as usize) as int == x as int / 64);
        assert((x & 63u64) as int == x as int % 64) by (bit_vector);
    }
    let wv = pre[(x >> 6u64) as usize];
    let b = (wv >> (x & 63u64)) & 1u64;
    proof {
        let sft = x & 63u64;
        assert(sft < 64) by (bit_vector) requires sft == (x & 63u64);
        assert(((x as int) % 64) as u64 == sft);
        assert(b <= 1) by (bit_vector) requires b == ((wv >> sft) & 1u64);
        assert(word_bit(pre@, x as int) == bit(wv, sft));
    }
    b as usize
}

/// Rows probed per batch.
pub const PROBE_BATCH: usize = 1024;

/// A candidate list of the rows `a..b`: `cr[0..n]` strictly increasing rows of `a..b` that hold every row of `a..b`
/// hitting an order.
pub open spec fn cands_ok(cr: Seq<usize>, n: int, sv: StoresView, seg: Seq<u8>, dl: int, a: int, b: int) -> bool {
    &&& 0 <= n <= cr.len()
    &&& forall|x: int| 0 <= x < n ==> a <= #[trigger] cr[x] < b
    &&& forall|x: int, y: int| 0 <= x < y < n ==> cr[x] < cr[y]
    &&& forall|r: int, j: int| a <= r < b && 0 <= j < n_o(sv) && #[trigger] line_hit(sv, seg, dl, r, j) ==>
            exists|x: int| 0 <= x < n && #[trigger] cr[x] == r
}

/// A candidate row that ships after `$2`, with the partition `p` and home slot `h` of its key.
pub open spec fn cand_slot(r: usize, p: usize, h: usize, sh: KmShape, sv: StoresView, dl: int) -> bool {
    &&& (r as int) < n_l(sv)
    &&& ls(sv)[r as int] > dl
    &&& p as int == part_of(mix(lk(sv)[r as int], sh.seed), sh.np as int) && p < sh.np
    &&& h as int == home_of(mix(lk(sv)[r as int], sh.seed), sh.len as int) && h < sh.len
}

/// A row of a candidate list lies at or after the row of an earlier position.
proof fn lemma_cands_order(cr: Seq<usize>, n: int, sv: StoresView, seg: Seq<u8>, dl: int, a: int, b: int, x: int, y: int)
    requires cands_ok(cr, n, sv, seg, dl, a, b), 0 <= x < n, 0 <= y < n, cr[y] > cr[x],
    ensures y > x,
{
    if y < x {
        assert(cr[y] < cr[x]);
    }
}

/// The lists after rows `lo..a` stay those after `lo..b` when rows `a..b` hit no order.
proof fn lemma_probe_miss_range(parts: Seq<PartHits>, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>, dl: int,
    lo: int, a: int, b: int)
    requires
        parts.len() == sh.np, lo <= a <= b,
        forall|q: int| 0 <= q < sh.np ==> part_hits_ok(#[trigger] parts[q], q, tabs, sh, sv, seg, dl, lo, a),
        forall|i: int, j: int| a <= i < b && 0 <= j < n_o(sv) ==> !#[trigger] line_hit(sv, seg, dl, i, j),
    ensures forall|q: int| 0 <= q < sh.np ==> part_hits_ok(#[trigger] parts[q], q, tabs, sh, sv, seg, dl, lo, b),
{
    assert forall|q: int| 0 <= q < sh.np implies part_hits_ok(#[trigger] parts[q], q, tabs, sh, sv, seg, dl, lo, b) by {
        let l = parts[q];
        assert(part_hits_ok(l, q, tabs, sh, sv, seg, dl, lo, a));
        assert forall|i2: int, j2: int| lo <= i2 < b && 0 <= j2 < n_o(sv) && #[trigger] line_hit(sv, seg, dl, i2, j2)
            && part_of_row(sv, sh, j2) == q implies exists|k: int| 0 <= k < plen(l) && l.rows@[k] == i2 by {
            if i2 >= a {
                assert(!line_hit(sv, seg, dl, i2, j2));
            }
        }
    }
}

/// Stage 1 of a batch `a..b`: the rows that ship after `$2` (with the pre-filter: whose key passes it, which reads
/// no ship date for most rows), into `c0[0..n]`, without a branch on the rows.
fn probe_first(c: ScanCols, pre: &Vec<u64>, pmask: u64, use_pre: bool, a: usize, b: usize, c0: &mut Vec<usize>,
    Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>, Ghost(dl): Ghost<int>) -> (n: usize)
    requires
        scan_cols_ok(c, sv, seg, dl), pre_ok(pre@, pmask, sv, seg, dl),
        a <= b <= c.nl, b - a <= old(c0)@.len(),
    ensures
        final(c0)@.len() == old(c0)@.len(), n <= b - a,
        cands_ok(final(c0)@, n as int, sv, seg, dl, a as int, b as int),
{
    let ghost len0 = c0@.len();
    let mut n: usize = 0;
    let mut r = a;
    while r < b
        invariant
            scan_cols_ok(c, sv, seg, dl), pre_ok(pre@, pmask, sv, seg, dl),
            a <= r <= b, b <= c.nl, b - a <= len0, c0@.len() == len0, n <= r - a,
            cands_ok(c0@, n as int, sv, seg, dl, a as int, r as int),
        decreases b - r,
    {
        let x: usize = if use_pre { pre_bit(pre, pmask, c.lkey[r]) } else if c.lship[r] > c.dl { 1 } else { 0 };
        proof {
            assert(x <= 1);
            assert forall|j: int| 0 <= j < n_o(sv) && #[trigger] line_hit(sv, seg, dl, r as int, j) implies x == 1 by {
                assert(ls(sv)[r as int] == c.lship@[r as int]);
                assert(ok(sv)[j] == lk(sv)[r as int]);
                assert(word_bit(pre@, ((ok(sv)[j] as u64) & pmask) as int));
            }
        }
        let ghost c00 = c0@;
        let ghost n0 = n as int;
        c0.set(n, r);
        n = n + x;
        proof {
            assert(c0@ == c00.update(n0, r));
            assert forall|y: int| 0 <= y < n0 implies #[trigger] c0@[y] == c00[y] by {}
            assert forall|y: int| 0 <= y < n implies a <= #[trigger] c0@[y] < r + 1 by {
                if y < n0 { assert(c0@[y] == c00[y]); }
            }
            assert forall|y: int, z: int| 0 <= y < z < n implies c0@[y] < c0@[z] by {
                assert(c0@[y] == c00[y]);
                if z < n0 { assert(c0@[z] == c00[z]); }
            }
            assert forall|r2: int, j: int| a <= r2 < r + 1 && 0 <= j < n_o(sv) && #[trigger] line_hit(sv, seg, dl, r2, j) implies
                exists|y: int| 0 <= y < n && #[trigger] c0@[y] == r2 by {
                if r2 < r {
                    let y = choose|y: int| 0 <= y < n0 && #[trigger] c00[y] == r2;
                    assert(c0@[y] == r2);
                } else {
                    assert(x == 1);
                    assert(c0@[n0] == r2);
                }
            }
        }
        r = r + 1;
    }
    n
}

/// The row after position `x` of a candidate list of `n` rows that ends at `b`.
pub open spec fn cbound(c0: Seq<usize>, n: int, b: int, x: int) -> int {
    if x < n { c0[x] as int } else { b }
}

/// Stage 2 of a batch `a..b`: the rows of `c0[0..n0]` that ship after `$2` and pass the map's filter, into
/// `cr[0..n]` with the partitions `cp` and home slots `ch` of their keys, without a branch on the rows.
fn probe_filter(c: ScanCols, tabs: &Vec<Vec<(i64, usize)>>, filts: &Vec<Vec<u64>>, sh: KmShape, c0: &Vec<usize>, n0: usize,
    a: usize, b: usize, cr: &mut Vec<usize>, cp: &mut Vec<usize>, ch: &mut Vec<usize>,
    Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>, Ghost(dl): Ghost<int>) -> (n: usize)
    requires
        scan_cols_ok(c, sv, seg, dl), km_ok(tabs@, filts@, sh, ok(sv), ord_sel(sv, seg, dl)), ok(sv).len() == n_o(sv),
        a <= b <= c.nl, cands_ok(c0@, n0 as int, sv, seg, dl, a as int, b as int),
        n0 <= old(cr)@.len(), old(cp)@.len() == old(cr)@.len(), old(ch)@.len() == old(cr)@.len(),
    ensures
        final(cr)@.len() == old(cr)@.len(), final(cp)@.len() == old(cr)@.len(), final(ch)@.len() == old(cr)@.len(),
        n <= n0, cands_ok(final(cr)@, n as int, sv, seg, dl, a as int, b as int),
        forall|x: int| 0 <= x < n ==> #[trigger] cand_slot(final(cr)@[x], final(cp)@[x], final(ch)@[x], sh, sv, dl),
{
    let ghost len0 = cr@.len();
    let mut n: usize = 0;
    let mut x: usize = 0;
    proof {
        assert forall|r2: int, j: int| a <= r2 < cbound(c0@, n0 as int, b as int, 0) && 0 <= j < n_o(sv)
            && #[trigger] line_hit(sv, seg, dl, r2, j) implies exists|z: int| 0 <= z < 0 && #[trigger] cr@[z] == r2 by {
            let y = choose|y: int| 0 <= y < n0 && #[trigger] c0@[y] == r2;
            if 0 < n0 {
                lemma_cands_order(c0@, n0 as int, sv, seg, dl, a as int, b as int, y, 0);
            }
        }
    }
    while x < n0
        invariant
            scan_cols_ok(c, sv, seg, dl), km_ok(tabs@, filts@, sh, ok(sv), ord_sel(sv, seg, dl)), ok(sv).len() == n_o(sv),
            a <= b <= c.nl, cands_ok(c0@, n0 as int, sv, seg, dl, a as int, b as int),
            n0 <= len0, cr@.len() == len0, cp@.len() == len0, ch@.len() == len0,
            x <= n0, n <= x,
            forall|z: int| 0 <= z < n ==> a <= #[trigger] cr@[z] < cbound(c0@, n0 as int, b as int, x as int),
            forall|z: int, y: int| 0 <= z < y < n ==> cr@[z] < cr@[y],
            forall|z: int| 0 <= z < n ==> #[trigger] cand_slot(cr@[z], cp@[z], ch@[z], sh, sv, dl),
            forall|r2: int, j: int| a <= r2 < cbound(c0@, n0 as int, b as int, x as int) && 0 <= j < n_o(sv)
                && #[trigger] line_hit(sv, seg, dl, r2, j) ==> exists|z: int| 0 <= z < n && #[trigger] cr@[z] == r2,
        decreases n0 - x,
    {
        let r = c0[x];
        let (p, h, maybe) = km_test(tabs, filts, sh, c.lkey[r], Ghost(ok(sv)), Ghost(ord_sel(sv, seg, dl)));
        let f: usize = if maybe { 1 } else { 0 };
        let g: usize = if c.lship[r] > c.dl { 1 } else { 0 };
        let y = f & g;
        proof {
            assert(y <= 1 && (y == 1) == (f == 1 && g == 1)) by (bit_vector) requires y == (f & g), f <= 1, g <= 1;
            assert(ls(sv)[r as int] == c.lship@[r as int]);
            assert forall|j: int| 0 <= j < n_o(sv) && #[trigger] line_hit(sv, seg, dl, r as int, j) implies y == 1 by {
                assert(ok(sv)[j] == lk(sv)[r as int]);
                assert(ord_sel(sv, seg, dl)(j));
            }
        }
        let ghost (cr0, cp0, ch0) = (cr@, cp@, ch@);
        let ghost nn = n as int;
        cr.set(n, r);
        cp.set(n, p);
        ch.set(n, h);
        n = n + y;
        proof {
            let bx = cbound(c0@, n0 as int, b as int, x as int);
            let bx1 = cbound(c0@, n0 as int, b as int, x + 1);
            assert(bx == r as int);
            assert(r as int <= bx1) by {
                if x + 1 < n0 { assert(c0@[x as int] < c0@[x + 1]); }
            }
            assert forall|z: int| 0 <= z < nn implies #[trigger] cr@[z] == cr0[z] && cp@[z] == cp0[z] && ch@[z] == ch0[z] by {}
            assert forall|z: int| 0 <= z < n implies a <= #[trigger] cr@[z] < bx1 by {
                if z < nn { assert(cr@[z] == cr0[z]); } else {
                    if x + 1 < n0 { assert(c0@[x as int] < c0@[x + 1]); }
                }
            }
            assert forall|z: int, w: int| 0 <= z < w < n implies cr@[z] < cr@[w] by {
                assert(cr@[z] == cr0[z]);
                if w < nn { assert(cr@[w] == cr0[w]); }
            }
            assert forall|z: int| 0 <= z < n implies #[trigger] cand_slot(cr@[z], cp@[z], ch@[z], sh, sv, dl) by {
                if z < nn { assert(cr@[z] == cr0[z] && cp@[z] == cp0[z] && ch@[z] == ch0[z]); }
                else { assert(c.lkey@[r as int] == lk(sv)[r as int]); }
            }
            assert forall|r2: int, j: int| a <= r2 < bx1 && 0 <= j < n_o(sv) && #[trigger] line_hit(sv, seg, dl, r2, j) implies
                exists|z: int| 0 <= z < n && #[trigger] cr@[z] == r2 by {
                if r2 < bx {
                    let z = choose|z: int| 0 <= z < nn && #[trigger] cr0[z] == r2;
                    assert(cr@[z] == r2);
                } else if r2 == bx {
                    assert(y == 1);
                    assert(cr@[nn] == r2);
                } else {
                    // a hit row after c0[x] and before the next candidate is no row of c0: impossible
                    let w = choose|w: int| 0 <= w < n0 && #[trigger] c0@[w] == r2;
                    lemma_cands_order(c0@, n0 as int, sv, seg, dl, a as int, b as int, x as int, w);
                    if x + 1 < n0 {
                        lemma_cands_order(c0@, n0 as int, sv, seg, dl, a as int, b as int, w, x + 1);
                    }
                }
            }
        }
        x = x + 1;
    }
    n
}

/// Bound of every lineitem value `l_extendedprice * (100 - l_discount)` (two `numeric(15,2)`: below `10^30`): `2^100`.
pub const VWIDE: i128 = 0x10_0000_0000_0000_0000_0000_0000;

/// The value of lineitem row `i`, exact for every row (no bound but the columns' types).
#[inline(always)]
fn hit_value(c: ScanCols, i: usize, Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>, Ghost(dl): Ghost<int>) -> (v: i128)
    requires scan_cols_ok(c, sv, seg, dl), i < c.nl,
    ensures v as int == line_value(sv, i as int), -VWIDE <= v <= VWIDE,
    no_unwind
{
    let p = c.lprice[i];
    let d = c.ldisc[i];
    proof {
        assert(num15(lp(sv)[i as int]) && num15(ld(sv)[i as int]));
        let (pi, di) = (p as int, 100 - d as int);
        assert(-1_000_000_000_000_000 < pi < 1_000_000_000_000_000);
        assert(-1_000_000_000_000_100 < di < 1_000_000_000_000_100);
        assert(-1_000_000_000_000_100_000_000_000_000_000 < pi * di < 1_000_000_000_000_100_000_000_000_000_000) by (nonlinear_arith)
            requires -1_000_000_000_000_000 < pi < 1_000_000_000_000_000, -1_000_000_000_000_100 < di < 1_000_000_000_000_100;
        assert(1_000_000_000_000_100_000_000_000_000_000 < VWIDE as int);
    }
    p * (100 - d)
}

/// Stage 3a of a batch: the entry of each candidate's home slot, `ce[x] = tabs[cp[x]][ch[x]]` (independent loads).
fn probe_peek(tabs: &Vec<Vec<(i64, usize)>>, sh: KmShape, cp: &Vec<usize>, ch: &Vec<usize>, nc: usize, ce: &mut Vec<(i64, usize)>,
    Ghost(filts): Ghost<Seq<Vec<u64>>>, Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>, Ghost(dl): Ghost<int>,
    Ghost(cr): Ghost<Seq<usize>>)
    requires
        km_ok(tabs@, filts, sh, ok(sv), ord_sel(sv, seg, dl)),
        nc <= cr.len(), cr.len() == cp@.len(), cp@.len() == ch@.len(), old(ce)@.len() == cp@.len(),
        forall|x: int| 0 <= x < nc ==> #[trigger] cand_slot(cr[x], cp@[x], ch@[x], sh, sv, dl),
    ensures
        final(ce)@.len() == old(ce)@.len(),
        forall|x: int| 0 <= x < nc ==> #[trigger] final(ce)@[x] == tabs@[cp@[x] as int]@[ch@[x] as int],
{
    let mut x: usize = 0;
    while x < nc
        invariant
            km_ok(tabs@, filts, sh, ok(sv), ord_sel(sv, seg, dl)),
            nc <= cr.len(), cr.len() == cp@.len(), cp@.len() == ch@.len(), ce@.len() == cp@.len(), x <= nc,
            forall|y: int| 0 <= y < nc ==> #[trigger] cand_slot(cr[y], cp@[y], ch@[y], sh, sv, dl),
            forall|y: int| 0 <= y < x ==> #[trigger] ce@[y] == tabs@[cp@[y] as int]@[ch@[y] as int],
        decreases nc - x,
    {
        let p = cp[x];
        let h = ch[x];
        proof {
            assert(cand_slot(cr[x as int], cp@[x as int], ch@[x as int], sh, sv, dl));
            assert(table_ok(tabs@[p as int]@, p as int, sh.np as int, sh.len as int, ok(sv), ord_sel(sv, seg, dl), sh.seed));
        }
        let v = tabs[p][h];
        let ghost ce0 = ce@;
        ce.set(x, v);
        proof {
            assert forall|y: int| 0 <= y < x + 1 implies #[trigger] ce@[y] == tabs@[cp@[y] as int]@[ch@[y] as int] by {
                if y < x { assert(ce@[y] == ce0[y]); }
            }
        }
        x = x + 1;
    }
}


/// One lineitem task: the hits of rows `lo..hi` (`HitOut`, built by the task).
pub struct ProbeTask {
    pub cols: ScanCols,
    pub tabs: Arc<Vec<Vec<(i64, usize)>>>,
    pub filts: Arc<Vec<Vec<u64>>>,
    pub sh: KmShape,
    pub pre: Arc<Vec<u64>>,
    pub pmask: u64,
    pub use_pre: bool,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
    pub seg: Ghost<Seq<u8>>,
    pub dl: Ghost<int>,
}

/// Append the hit `(s, v)` of row `i` to the list of partition `p`.
fn push_hit(parts: &mut Vec<PartHits>, p: usize, s: usize, v: i128, Ghost(i): Ghost<int>)
    requires p < old(parts)@.len(),
    ensures
        final(parts)@.len() == old(parts)@.len(),
        forall|q: int| 0 <= q < old(parts)@.len() && q != p ==> #[trigger] final(parts)@[q] == old(parts)@[q],
        final(parts)@[p as int].hs@ == old(parts)@[p as int].hs@.push(s),
        final(parts)@[p as int].hv@ == old(parts)@[p as int].hv@.push(v),
        final(parts)@[p as int].rows@ == old(parts)@[p as int].rows@.push(i),
{
    let l = &mut parts[p];
    l.hs.push(s);
    l.hv.push(v);
    l.rows = Ghost(l.rows@.push(i));
}

/// The lists after rows `lo..i` with partition `p`'s list extended by the hit of row `i` on slot `s`.
proof fn lemma_probe_hit(parts0: Seq<PartHits>, parts1: Seq<PartHits>, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView,
    seg: Seq<u8>, dl: int, lo: int, i: int, p: int, s: int, j: int, v: i128)
    requires
        omap_ok(tabs, sh, sv, seg, dl), keys_unique(ok(sv)),
        parts0.len() == sh.np, parts1.len() == sh.np, 0 <= p < sh.np, lo <= i,
        forall|q: int| 0 <= q < sh.np ==> part_hits_ok(#[trigger] parts0[q], q, tabs, sh, sv, seg, dl, lo, i),
        forall|q: int| 0 <= q < sh.np && q != p ==> #[trigger] parts1[q] == parts0[q],
        parts1[p].hs@ == parts0[p].hs@.push(s as usize), parts1[p].hv@ == parts0[p].hv@.push(v),
        parts1[p].rows@ == parts0[p].rows@.push(i),
        0 <= s < sh.len, s <= usize::MAX, used(tabs[p]@, s), slot_row(tabs, p, s) == j, line_hit(sv, seg, dl, i, j),
        v as int == line_value(sv, i), -VWIDE <= v <= VWIDE,
    ensures forall|q: int| 0 <= q < sh.np ==> part_hits_ok(#[trigger] parts1[q], q, tabs, sh, sv, seg, dl, lo, i + 1),
{
    lemma_slot_part(tabs, sh, sv, seg, dl, p, s);
    assert forall|q: int| 0 <= q < sh.np implies part_hits_ok(#[trigger] parts1[q], q, tabs, sh, sv, seg, dl, lo, i + 1) by {
        let l0 = parts0[q];
        let l1 = parts1[q];
        assert(part_hits_ok(l0, q, tabs, sh, sv, seg, dl, lo, i));
        if q != p {
            assert(l1 == l0);
            assert forall|i2: int, j2: int| lo <= i2 < i + 1 && 0 <= j2 < n_o(sv) && #[trigger] line_hit(sv, seg, dl, i2, j2)
                && part_of_row(sv, sh, j2) == q implies exists|k: int| 0 <= k < plen(l1) && l1.rows@[k] == i2 by {
                if i2 == i {
                    assert(ok(sv)[j2] == lk(sv)[i] && ok(sv)[j] == lk(sv)[i]);
                    assert(j2 == j);
                }
            }
        } else {
            let n0 = plen(l0);
            assert(plen(l1) == n0 + 1);
            assert forall|k: int| 0 <= k < plen(l1) implies lo <= #[trigger] l1.rows@[k] < i + 1 by {
                if k < n0 { assert(l1.rows@[k] == l0.rows@[k]); }
            }
            assert forall|k1: int, k2: int| 0 <= k1 < k2 < plen(l1) implies l1.rows@[k1] < l1.rows@[k2] by {
                if k2 < n0 { assert(l1.rows@[k1] == l0.rows@[k1] && l1.rows@[k2] == l0.rows@[k2]); } else { assert(l1.rows@[k1] == l0.rows@[k1]); }
            }
            assert forall|k: int| 0 <= k < plen(l1) implies {
                &&& #[trigger] l1.hs@[k] < sh.len
                &&& used(tabs[q]@, l1.hs@[k] as int)
                &&& line_hit(sv, seg, dl, l1.rows@[k], slot_row(tabs, q, l1.hs@[k] as int))
                &&& l1.hv@[k] as int == line_value(sv, l1.rows@[k])
                &&& -VWIDE <= l1.hv@[k] <= VWIDE
            } by {
                if k < n0 {
                    assert(l1.hs@[k] == l0.hs@[k] && l1.hv@[k] == l0.hv@[k] && l1.rows@[k] == l0.rows@[k]);
                }
            }
            assert forall|i2: int, j2: int| lo <= i2 < i + 1 && 0 <= j2 < n_o(sv) && #[trigger] line_hit(sv, seg, dl, i2, j2)
                && part_of_row(sv, sh, j2) == q implies exists|k: int| 0 <= k < plen(l1) && l1.rows@[k] == i2 by {
                if i2 < i {
                    let k = choose|k: int| 0 <= k < plen(l0) && l0.rows@[k] == i2;
                    assert(l1.rows@[k] == i2);
                } else {
                    assert(l1.rows@[n0] == i2);
                }
            }
        }
    }
}

/// The lists after rows `lo..i` stay those after `lo..i + 1` when row `i` hits no order.
proof fn lemma_probe_miss(parts: Seq<PartHits>, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>, dl: int,
    lo: int, i: int)
    requires
        parts.len() == sh.np, lo <= i,
        forall|q: int| 0 <= q < sh.np ==> part_hits_ok(#[trigger] parts[q], q, tabs, sh, sv, seg, dl, lo, i),
        forall|j: int| 0 <= j < n_o(sv) ==> !#[trigger] line_hit(sv, seg, dl, i, j),
    ensures forall|q: int| 0 <= q < sh.np ==> part_hits_ok(#[trigger] parts[q], q, tabs, sh, sv, seg, dl, lo, i + 1),
{
    assert forall|q: int| 0 <= q < sh.np implies part_hits_ok(#[trigger] parts[q], q, tabs, sh, sv, seg, dl, lo, i + 1) by {
        let l = parts[q];
        assert(part_hits_ok(l, q, tabs, sh, sv, seg, dl, lo, i));
        assert forall|i2: int, j2: int| lo <= i2 < i + 1 && 0 <= j2 < n_o(sv) && #[trigger] line_hit(sv, seg, dl, i2, j2)
            && part_of_row(sv, sh, j2) == q implies exists|k: int| 0 <= k < plen(l) && l.rows@[k] == i2 by {
            if i2 == i {
                assert(!line_hit(sv, seg, dl, i, j2));
            }
        }
    }
}

impl WorkerTask for ProbeTask {
    type Output = HitOut;

    open spec fn pre(&self) -> bool {
        &&& scan_cols_ok(self.cols, self.sv@, self.seg@, self.dl@)
        &&& km_ok(self.tabs@, self.filts@, self.sh, ok(self.sv@), ord_sel(self.sv@, self.seg@, self.dl@)) && ok(self.sv@).len() == n_o(self.sv@)
        &&& omap_ok(self.tabs@, self.sh, self.sv@, self.seg@, self.dl@)
        &&& pre_ok(self.pre@, self.pmask, self.sv@, self.seg@, self.dl@)
        &&& self.lo <= self.hi <= self.cols.nl
    }

    open spec fn post(&self, out: HitOut) -> bool {
        out.ok ==> hits_ok(out, self.tabs@, self.sh, self.sv@, self.seg@, self.dl@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: HitOut) {
        let c = self.cols;
        let tabs: &Vec<Vec<(i64, usize)>> = &*self.tabs;
        let filts: &Vec<Vec<u64>> = &*self.filts;
        let sh = self.sh;
        let lo = self.lo;
        let hi = self.hi;
        let pre: &Vec<u64> = &*self.pre;
        let (pmask, use_pre) = (self.pmask, self.use_pre);
        let ghost (sv, seg, dl) = (self.sv@, self.seg@, self.dl@);
        let mut parts: Vec<PartHits> = Vec::new();
        let mut q: usize = 0;
        while q < sh.np
            invariant
                q <= sh.np, parts@.len() == q,
                forall|q2: int| 0 <= q2 < q ==> (#[trigger] parts@[q2]).hs@.len() == 0 && parts@[q2].hv@.len() == 0 && parts@[q2].rows@.len() == 0,
            decreases sh.np - q,
        {
            parts.push(PartHits { hs: Vec::new(), hv: Vec::new(), rows: Ghost(Seq::empty()) });
            q = q + 1;
        }
        proof {
            assert forall|q2: int| 0 <= q2 < sh.np implies part_hits_ok(#[trigger] parts@[q2], q2, tabs@, sh, sv, seg, dl, lo as int, lo as int) by {
                assert(parts@[q2].rows@.len() == 0);
            }
        }
        // batches: rows that pass the first test, then those that pass the map's filter, then the table probes; the
        // first two stages have no branch on the rows and the third has independent loads
        let mut c0: Vec<usize> = vec![0usize; PROBE_BATCH];
        let mut cr: Vec<usize> = vec![0usize; PROBE_BATCH];
        let mut cp: Vec<usize> = vec![0usize; PROBE_BATCH];
        let mut ch: Vec<usize> = vec![0usize; PROBE_BATCH];
        let mut ce: Vec<(i64, usize)> = vec![(0i64, 0usize); PROBE_BATCH];
        let mut i = lo;
        while i < hi
            invariant
                scan_cols_ok(c, sv, seg, dl), km_ok(tabs@, filts@, sh, ok(sv), ord_sel(sv, seg, dl)), ok(sv).len() == n_o(sv),
                omap_ok(tabs@, sh, sv, seg, dl), pre_ok(pre@, pmask, sv, seg, dl),
                lo <= i <= hi, hi <= c.nl, parts@.len() == sh.np,
                c0@.len() == PROBE_BATCH, cr@.len() == PROBE_BATCH, cp@.len() == PROBE_BATCH, ch@.len() == PROBE_BATCH,
                ce@.len() == PROBE_BATCH,
                forall|q2: int| 0 <= q2 < sh.np ==> part_hits_ok(#[trigger] parts@[q2], q2, tabs@, sh, sv, seg, dl, lo as int, i as int),
            decreases hi - i,
        {
            let e = if hi - i > PROBE_BATCH { i + PROBE_BATCH } else { hi };
            let n0 = probe_first(c, pre, pmask, use_pre, i, e, &mut c0, Ghost(sv), Ghost(seg), Ghost(dl));
            let nc = probe_filter(c, tabs, filts, sh, &c0, n0, i, e, &mut cr, &mut cp, &mut ch, Ghost(sv), Ghost(seg), Ghost(dl));
            // the home entries of all candidates first: independent loads, no branch on their contents
            probe_peek(tabs, sh, &cp, &ch, nc, &mut ce, Ghost(filts@), Ghost(sv), Ghost(seg), Ghost(dl), Ghost(cr@));
            let mut z: usize = 0;
            let ghost mut cur: int = i as int;
            while z < nc
                invariant
                    scan_cols_ok(c, sv, seg, dl), km_ok(tabs@, filts@, sh, ok(sv), ord_sel(sv, seg, dl)), ok(sv).len() == n_o(sv),
                    omap_ok(tabs@, sh, sv, seg, dl),
                    lo <= i <= cur <= e, e <= hi, hi <= c.nl, parts@.len() == sh.np,
                    cr@.len() == PROBE_BATCH, cp@.len() == PROBE_BATCH, ch@.len() == PROBE_BATCH,
                    cands_ok(cr@, nc as int, sv, seg, dl, i as int, e as int), z <= nc,
                    forall|x: int| 0 <= x < nc ==> #[trigger] cand_slot(cr@[x], cp@[x], ch@[x], sh, sv, dl),
                    ce@.len() == PROBE_BATCH,
                    forall|x: int| 0 <= x < nc ==> #[trigger] ce@[x] == tabs@[cp@[x] as int]@[ch@[x] as int],
                    z < nc ==> cur <= cr@[z as int],
                    forall|w: int| 0 <= w < z ==> #[trigger] cr@[w] < cur,
                    forall|q2: int| 0 <= q2 < sh.np ==> part_hits_ok(#[trigger] parts@[q2], q2, tabs@, sh, sv, seg, dl, lo as int, cur),
                decreases nc - z,
            {
                let r = cr[z];
                proof {
                    assert forall|r2: int, j: int| cur <= r2 < r && 0 <= j < n_o(sv) implies !#[trigger] line_hit(sv, seg, dl, r2, j) by {
                        if line_hit(sv, seg, dl, r2, j) {
                            let w = choose|w: int| 0 <= w < nc && #[trigger] cr@[w] == r2;
                            if w < z {
                                assert(cr@[w] < cur);
                            } else {
                                if w > z { assert(cr@[z as int] < cr@[w]); }
                            }
                        }
                    }
                    lemma_probe_miss_range(parts@, tabs@, sh, sv, seg, dl, lo as int, cur, r as int);
                    assert(cand_slot(cr@[z as int], cp@[z as int], ch@[z as int], sh, sv, dl));
                    assert(c.lkey@[r as int] == lk(sv)[r as int]);
                }
                match km_find_peek(tabs, Ghost(filts@), sh, cp[z], ch[z], c.lkey[r], ce[z], Ghost(ok(sv)), Ghost(ord_sel(sv, seg, dl))) {
                    Lookup::Found(j, p, s) => {
                        let v = hit_value(c, r, Ghost(sv), Ghost(seg), Ghost(dl));
                        proof {
                            assert(ord_sel(sv, seg, dl)(j as int));
                            assert(line_hit(sv, seg, dl, r as int, j as int));
                            assert(slot_row(tabs@, p as int, s as int) == j as int);
                        }
                        let ghost parts0 = parts@;
                        push_hit(&mut parts, p, s, v, Ghost(r as int));
                        proof {
                            assert forall|q2: int| 0 <= q2 < sh.np && q2 != p implies #[trigger] parts@[q2] == parts0[q2] by {}
                            lemma_probe_hit(parts0, parts@, tabs@, sh, sv, seg, dl, lo as int, r as int, p as int, s as int, j as int, v);
                        }
                    },
                    Lookup::Absent => {
                        proof {
                            assert forall|j2: int| 0 <= j2 < n_o(sv) implies !#[trigger] line_hit(sv, seg, dl, r as int, j2) by {
                                if line_hit(sv, seg, dl, r as int, j2) {
                                    assert(ok(sv)[j2] == lk(sv)[r as int]);
                                    assert(!ord_sel(sv, seg, dl)(j2));
                                }
                            }
                            lemma_probe_miss(parts@, tabs@, sh, sv, seg, dl, lo as int, r as int);
                        }
                    },
                    Lookup::Unknown => {
                        return HitOut { parts, ok: false };
                    },
                }
                proof {
                    assert forall|w: int| 0 <= w < z + 1 implies #[trigger] cr@[w] < r + 1 by {
                        if w < z { assert(cr@[w] < cur); }
                    }
                    if z + 1 < nc {
                        assert(cr@[z as int] < cr@[z + 1]);
                    }
                    cur = r + 1;
                }
                z = z + 1;
            }
            proof {
                assert forall|r2: int, j: int| cur <= r2 < e && 0 <= j < n_o(sv) implies !#[trigger] line_hit(sv, seg, dl, r2, j) by {
                    if line_hit(sv, seg, dl, r2, j) {
                        let w = choose|w: int| 0 <= w < nc && #[trigger] cr@[w] == r2;
                        assert(cr@[w] < cur);
                    }
                }
                lemma_probe_miss_range(parts@, tabs@, sh, sv, seg, dl, lo as int, cur, e as int);
            }
            i = e;
        }
        HitOut { parts, ok: true }
    }
}

// ------------------------------------------------------------------------------------------------ hit sums

/// Sum of the values of the entries `0..k` of a list that hit slot `s`.
pub open spec fn hsum(l: PartHits, s: int, k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else {
        hsum(l, s, k - 1) + if l.hs@[k - 1] as int == s { l.hv@[k - 1] as int } else { 0 }
    }
}

/// Number of the entries `0..k` of a list that hit slot `s`.
pub open spec fn hcnt(l: PartHits, s: int, k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else {
        hcnt(l, s, k - 1) + if l.hs@[k - 1] as int == s { 1int } else { 0int }
    }
}

/// Partition `p`'s list of task `t`.
pub open spec fn plist(hits: Seq<HitOut>, p: int, t: int) -> PartHits {
    hits[t].parts@[p]
}

/// Sums and counts of slot `s` of partition `p` over the whole lists of tasks `0..t`.
pub open spec fn tsum(hits: Seq<HitOut>, p: int, s: int, t: int) -> int
    decreases t,
{
    if t <= 0 { 0 } else { tsum(hits, p, s, t - 1) + hsum(plist(hits, p, t - 1), s, plen(plist(hits, p, t - 1))) }
}

pub open spec fn tcnt(hits: Seq<HitOut>, p: int, s: int, t: int) -> int
    decreases t,
{
    if t <= 0 { 0 } else { tcnt(hits, p, s, t - 1) + hcnt(plist(hits, p, t - 1), s, plen(plist(hits, p, t - 1))) }
}

/// Sum of the absolute values of the entries `0..k` of a list that hit slot `s`.
pub open spec fn habs(l: PartHits, s: int, k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else {
        habs(l, s, k - 1) + if l.hs@[k - 1] as int == s { abs(l.hv@[k - 1] as int) } else { 0 }
    }
}

/// Absolute sums of slot `s` of partition `p` over the whole lists of tasks `0..t`.
pub open spec fn tasum(hits: Seq<HitOut>, p: int, s: int, t: int) -> int
    decreases t,
{
    if t <= 0 { 0 } else { tasum(hits, p, s, t - 1) + habs(plist(hits, p, t - 1), s, plen(plist(hits, p, t - 1))) }
}

/// A list's partial sums are within their absolute sums.
proof fn lemma_habs_bound(l: PartHits, s: int, k: int)
    requires 0 <= k <= plen(l), l.hv@.len() == plen(l), l.hs@.len() == plen(l),
    ensures 0 <= habs(l, s, k), -habs(l, s, k) <= hsum(l, s, k) <= habs(l, s, k),
    decreases k,
{
    if k > 0 {
        lemma_habs_bound(l, s, k - 1);
    }
}

/// The tasks' partial sums are within their absolute sums.
proof fn lemma_tasum_bound(hits: Seq<HitOut>, bounds: Seq<int>, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>,
    dl: int, p: int, s: int, t: int)
    requires all_hits_ok(hits, bounds, tabs, sh, sv, seg, dl), 0 <= p < sh.np, 0 <= t <= hits.len(),
    ensures 0 <= tasum(hits, p, s, t), -tasum(hits, p, s, t) <= tsum(hits, p, s, t) <= tasum(hits, p, s, t),
    decreases t,
{
    if t > 0 {
        lemma_tasum_bound(hits, bounds, tabs, sh, sv, seg, dl, p, s, t - 1);
        let l = plist(hits, p, t - 1);
        lemma_plist_ok(hits, bounds, tabs, sh, sv, seg, dl, p, t - 1);
        lemma_habs_bound(l, s, plen(l));
    }
}

/// An unused slot has no hits in a list.
proof fn lemma_hcnt_unused(l: PartHits, p: int, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>, dl: int,
    lo: int, hi: int, s: int, k: int)
    requires part_hits_ok(l, p, tabs, sh, sv, seg, dl, lo, hi), 0 <= p < tabs.len(), !used(tabs[p]@, s), 0 <= k <= plen(l),
    ensures hcnt(l, s, k) == 0, hsum(l, s, k) == 0, habs(l, s, k) == 0,
    decreases k,
{
    if k > 0 {
        lemma_hcnt_unused(l, p, tabs, sh, sv, seg, dl, lo, hi, s, k - 1);
        assert(l.hs@[k - 1] < sh.len);
        assert(used(tabs[p]@, l.hs@[k - 1] as int));
    }
}

/// Rows `a..b` do not hit order `j`: its quantities over them are zero.
pub proof fn lemma_no_hits(sv: StoresView, seg: Seq<u8>, dl: int, j: int, a: int, b: int)
    requires a <= b, forall|i: int| a <= i < b ==> !#[trigger] line_hit(sv, seg, dl, i, j),
    ensures order_sum(sv, seg, dl, j, a, b) == 0, order_count(sv, seg, dl, j, a, b) == 0, order_abs(sv, seg, dl, j, a, b) == 0,
    decreases b - a,
{
    if b > a {
        lemma_no_hits(sv, seg, dl, j, a, b - 1);
        assert(!line_hit(sv, seg, dl, b - 1, j));
    }
}

/// The row after the entries `0..k` of a list over `lo..hi`.
pub open spec fn nxt(l: PartHits, hi: int, k: int) -> int {
    if k < plen(l) { l.rows@[k] } else { hi }
}

/// One task's list: the entries `0..k` of slot `s` add up to its order's quantities over the rows before entry `k`.
proof fn lemma_hits_prefix(l: PartHits, p: int, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>, dl: int,
    lo: int, hi: int, s: int, k: int)
    requires
        part_hits_ok(l, p, tabs, sh, sv, seg, dl, lo, hi), omap_ok(tabs, sh, sv, seg, dl), keys_unique(ok(sv)),
        0 <= p < sh.np, 0 <= s < sh.len, used(tabs[p]@, s), lo <= hi, 0 <= k <= plen(l),
    ensures
        lo <= nxt(l, hi, k) <= hi,
        hsum(l, s, k) == order_sum(sv, seg, dl, slot_row(tabs, p, s), lo, nxt(l, hi, k)),
        hcnt(l, s, k) == order_count(sv, seg, dl, slot_row(tabs, p, s), lo, nxt(l, hi, k)),
        habs(l, s, k) == order_abs(sv, seg, dl, slot_row(tabs, p, s), lo, nxt(l, hi, k)),
    decreases k,
{
    let j = slot_row(tabs, p, s);
    lemma_slot_part(tabs, sh, sv, seg, dl, p, s);
    if k == 0 {
        assert forall|i: int| lo <= i < nxt(l, hi, 0) implies !#[trigger] line_hit(sv, seg, dl, i, j) by {
            if line_hit(sv, seg, dl, i, j) {
                let k2 = choose|k2: int| 0 <= k2 < plen(l) && l.rows@[k2] == i;
                if k2 > 0 { assert(l.rows@[0] < l.rows@[k2]); }
            }
        }
        lemma_no_hits(sv, seg, dl, j, lo, nxt(l, hi, 0));
    } else {
        lemma_hits_prefix(l, p, tabs, sh, sv, seg, dl, lo, hi, s, k - 1);
        let r = l.rows@[k - 1];
        let e = nxt(l, hi, k);
        assert(lo <= r < hi);
        if k < plen(l) { assert(l.rows@[k - 1] < l.rows@[k]); }
        assert(r < e);
        // the rows strictly between entries k - 1 and k hit nothing of the partition
        assert forall|i: int| r + 1 <= i < e implies !#[trigger] line_hit(sv, seg, dl, i, j) by {
            if line_hit(sv, seg, dl, i, j) {
                let k2 = choose|k2: int| 0 <= k2 < plen(l) && l.rows@[k2] == i;
                if k2 < k { if k2 < k - 1 { assert(l.rows@[k2] < l.rows@[k - 1]); } }
                else if k2 > k { assert(l.rows@[k] < l.rows@[k2]); }
            }
        }
        lemma_no_hits(sv, seg, dl, j, r + 1, e);
        lemma_order_split(sv, seg, dl, j, lo, r, r + 1);
        lemma_order_split(sv, seg, dl, j, lo, r + 1, e);
        // entry k - 1 hits j exactly when its slot is s
        let s2 = l.hs@[k - 1] as int;
        let j2 = slot_row(tabs, p, s2);
        assert(s2 < sh.len && used(tabs[p]@, s2));
        assert(line_hit(sv, seg, dl, r, j2));
        lemma_slot_part(tabs, sh, sv, seg, dl, p, s2);
        if line_hit(sv, seg, dl, r, j) {
            assert(ok(sv)[j] == ok(sv)[j2]);
            assert(j == j2);
            lemma_slot_injective(tabs, sh, sv, seg, dl, p, s, p, s2);
        }
    }
}

/// The lineitem tasks' hits cover rows `0..n_l` in consecutive ranges `bounds`.
pub open spec fn all_hits_ok(hits: Seq<HitOut>, bounds: Seq<int>, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView,
    seg: Seq<u8>, dl: int) -> bool
{
    &&& bounds.len() == hits.len() + 1
    &&& bounds[0] == 0 && bounds[hits.len() as int] == n_l(sv)
    &&& forall|t: int| 0 <= t < hits.len() ==> bounds[t] <= #[trigger] bounds[t + 1]
    &&& forall|t: int| 0 <= t < hits.len() ==> hits_ok(#[trigger] hits[t], tabs, sh, sv, seg, dl, bounds[t], bounds[t + 1])
}

/// Partition `p`'s list of task `t` is consistent over its rows.
proof fn lemma_plist_ok(hits: Seq<HitOut>, bounds: Seq<int>, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>,
    dl: int, p: int, t: int)
    requires all_hits_ok(hits, bounds, tabs, sh, sv, seg, dl), 0 <= p < sh.np, 0 <= t < hits.len(),
    ensures part_hits_ok(plist(hits, p, t), p, tabs, sh, sv, seg, dl, bounds[t], bounds[t + 1]),
{
    assert(hits_ok(hits[t], tabs, sh, sv, seg, dl, bounds[t], bounds[t + 1]));
}

/// The lists of tasks `0..t` add up, for a used slot, to its order's quantities over rows `0..bounds[t]`.
proof fn lemma_tsum(hits: Seq<HitOut>, bounds: Seq<int>, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>, dl: int,
    p: int, s: int, t: int)
    requires
        all_hits_ok(hits, bounds, tabs, sh, sv, seg, dl), omap_ok(tabs, sh, sv, seg, dl), keys_unique(ok(sv)),
        0 <= p < sh.np, 0 <= s < sh.len, used(tabs[p]@, s), 0 <= t <= hits.len(),
    ensures
        tsum(hits, p, s, t) == order_sum(sv, seg, dl, slot_row(tabs, p, s), 0, bounds[t]),
        tcnt(hits, p, s, t) == order_count(sv, seg, dl, slot_row(tabs, p, s), 0, bounds[t]),
        tasum(hits, p, s, t) == order_abs(sv, seg, dl, slot_row(tabs, p, s), 0, bounds[t]),
    decreases t,
{
    let j = slot_row(tabs, p, s);
    if t > 0 {
        lemma_tsum(hits, bounds, tabs, sh, sv, seg, dl, p, s, t - 1);
        let l = plist(hits, p, t - 1);
        let t1 = t - 1;
        lemma_plist_ok(hits, bounds, tabs, sh, sv, seg, dl, p, t1);
        assert(bounds[t1] <= bounds[t1 + 1]);
        lemma_hits_prefix(l, p, tabs, sh, sv, seg, dl, bounds[t - 1], bounds[t], s, plen(l));
        lemma_bounds_nonneg(hits, bounds, tabs, sh, sv, seg, dl, t - 1);
        lemma_order_split(sv, seg, dl, j, 0, bounds[t - 1], bounds[t]);
    }
}

/// The bounds are non-negative.
proof fn lemma_bounds_nonneg(hits: Seq<HitOut>, bounds: Seq<int>, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView,
    seg: Seq<u8>, dl: int, t: int)
    requires all_hits_ok(hits, bounds, tabs, sh, sv, seg, dl), 0 <= t <= hits.len(),
    ensures 0 <= bounds[t] <= n_l(sv),
    decreases t,
{
    if t > 0 {
        lemma_bounds_nonneg(hits, bounds, tabs, sh, sv, seg, dl, t - 1);
        let t1 = t - 1;
        assert(bounds[t1] <= bounds[t1 + 1]);
    }
    lemma_bounds_upper(hits, bounds, tabs, sh, sv, seg, dl, t);
}

proof fn lemma_bounds_upper(hits: Seq<HitOut>, bounds: Seq<int>, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView,
    seg: Seq<u8>, dl: int, t: int)
    requires all_hits_ok(hits, bounds, tabs, sh, sv, seg, dl), 0 <= t <= hits.len(),
    ensures bounds[t] <= n_l(sv),
    decreases hits.len() - t,
{
    if t < hits.len() {
        lemma_bounds_upper(hits, bounds, tabs, sh, sv, seg, dl, t + 1);
        assert(bounds[t] <= bounds[t + 1]);
    }
}

/// An unused slot has no hits in any list.
proof fn lemma_tcnt_unused(hits: Seq<HitOut>, bounds: Seq<int>, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>,
    dl: int, p: int, s: int, t: int)
    requires all_hits_ok(hits, bounds, tabs, sh, sv, seg, dl), 0 <= p < sh.np, p < tabs.len(), !used(tabs[p]@, s), 0 <= t <= hits.len(),
    ensures tcnt(hits, p, s, t) == 0, tsum(hits, p, s, t) == 0, tasum(hits, p, s, t) == 0,
    decreases t,
{
    if t > 0 {
        lemma_tcnt_unused(hits, bounds, tabs, sh, sv, seg, dl, p, s, t - 1);
        let l = plist(hits, p, t - 1);
        lemma_plist_ok(hits, bounds, tabs, sh, sv, seg, dl, p, t - 1);
        lemma_hcnt_unused(l, p, tabs, sh, sv, seg, dl, bounds[t - 1], bounds[t], s, plen(l));
    }
}

/// Counts are non-negative.
proof fn lemma_hcnt_nonneg(hits: Seq<HitOut>, l: PartHits, p: int, t: int, k: int)
    ensures
        forall|s: int| #[trigger] hcnt(l, s, k) >= 0,
        forall|s: int| #[trigger] tcnt(hits, p, s, t) >= 0,
{
    assert forall|s: int| #[trigger] hcnt(l, s, k) >= 0 by {
        lemma_hcnt_nonneg1(l, s, k);
    }
    assert forall|s: int| #[trigger] tcnt(hits, p, s, t) >= 0 by {
        lemma_tcnt_nonneg1(hits, p, s, t);
    }
}

proof fn lemma_hcnt_nonneg1(l: PartHits, s: int, k: int)
    ensures hcnt(l, s, k) >= 0,
    decreases k,
{
    if k > 0 { lemma_hcnt_nonneg1(l, s, k - 1); }
}

proof fn lemma_tcnt_nonneg1(hits: Seq<HitOut>, p: int, s: int, t: int)
    ensures tcnt(hits, p, s, t) >= 0,
    decreases t,
{
    if t > 0 { lemma_tcnt_nonneg1(hits, p, s, t - 1); lemma_hcnt_nonneg1(plist(hits, p, t - 1), s, plen(plist(hits, p, t - 1))); }
}

// ------------------------------------------------------------------------------------------------ 4. groups

/// The groups of one partition: distinct orders with their sums over all lineitem rows (within `VMAX` per hit), and
/// every hit order of the partition is among them.
pub open spec fn agg_ok(gj: Seq<usize>, gs: Seq<i128>, p: int, sh: KmShape, sv: StoresView, seg: Seq<u8>, dl: int) -> bool {
    &&& gj.len() == gs.len()
    &&& forall|g: int| 0 <= g < gj.len() ==> (#[trigger] gj[g] as int) < n_o(sv)
            && order_count(sv, seg, dl, gj[g] as int, 0, n_l(sv)) > 0
            && gs[g] as int == order_sum(sv, seg, dl, gj[g] as int, 0, n_l(sv))
            && order_abs(sv, seg, dl, gj[g] as int, 0, n_l(sv)) <= i128_max()
            && part_of_row(sv, sh, gj[g] as int) == p
    &&& gj.no_duplicates()
    &&& forall|j: int| 0 <= j < n_o(sv) && #[trigger] order_count(sv, seg, dl, j, 0, n_l(sv)) > 0
            && part_of_row(sv, sh, j) == p ==> gj.contains(j as usize)
}

/// One aggregation task: the groups of partition `p` and their top 10. The task allocates its slot index (one entry
/// per slot: 0, or 1 + the group of the slot) and its group lists (slots and sums).
pub struct AggTask {
    pub hits: Arc<Vec<HitOut>>,
    pub nt: usize,
    pub bounds: Ghost<Seq<int>>,
    pub tabs: Arc<Vec<Vec<(i64, usize)>>>,
    pub sh: KmShape,
    pub p: usize,
    /// Room for `cap` groups.
    pub cap: usize,
    pub odate: &'static [i32],
    pub sv: Ghost<StoresView>,
    pub seg: Ghost<Seq<u8>>,
    pub dl: Ghost<int>,
    pub ps: Ghost<Seq<Literal>>,
}

/// An aggregation task's result: the top 10 of the partition's groups, the groups (ghost), and whether its checks
/// held.
pub struct AggOut {
    pub top: Top,
    pub gj: Ghost<Seq<usize>>,
    pub gs: Ghost<Seq<i128>>,
    pub ok: bool,
    /// A group whose absolute sum passed `i128::MAX` (orders row `om`): the statement's capacity is exceeded.
    pub ovf: bool,
    pub om: usize,
}

/// The facts of the groups of a partition that the combination needs.
pub open spec fn agg_out_ok(o: AggOut, p: int, sh: KmShape, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& agg_ok(o.gj@, o.gs@, p, sh, sv, seg_of(ps), dl_of(ps))
    &&& groups_final(o.gj@, o.gs@, sv, ps)
    &&& top_inv(o.top, o.gj@, o.gs@, sv, ps)
}

/// The first hit of slot `s` opens group `ng`.
proof fn agg_new_group(hits: Seq<HitOut>, l: PartHits, p: int, t: int, k: int, s: int, len: int, ng: int,
    idx0: Seq<u32>, idx1: Seq<u32>, gsl0: Seq<usize>, gsl1: Seq<usize>, gs0: Seq<i128>, gs1: Seq<i128>, v: i128)
    requires
        0 <= k < plen(l), k < l.hs@.len(), k < l.hv@.len(), l.hs@[k] as int == s, l.hv@[k] == v,
        0 <= s < len, 0 <= ng, ng == gsl0.len(), ng + 1 < 0xFFFF_FFFF, idx0.len() == len, gsl0.len() == gs0.len(),
        idx0[s] == 0u32,
        idx1 == idx0.update(s, (ng + 1) as u32), gsl1 == gsl0.push(s as usize), gs1 == gs0.push(v),
        forall|s2: int| #[trigger] hcnt(l, s2, k) >= 0,
        forall|s2: int| #[trigger] tcnt(hits, p, s2, t) >= 0,
        hsum(l, s, k + 1) == hsum(l, s, k) + v, hcnt(l, s, k + 1) == hcnt(l, s, k) + 1,
        forall|s2: int| s2 != s ==> #[trigger] hsum(l, s2, k + 1) == hsum(l, s2, k) && hcnt(l, s2, k + 1) == hcnt(l, s2, k),
        forall|s2: int| 0 <= s2 < len ==> (#[trigger] idx0[s2] == 0u32) == (tcnt(hits, p, s2, t) + hcnt(l, s2, k) == 0),
        forall|s2: int| 0 <= s2 < len && tcnt(hits, p, s2, t) + hcnt(l, s2, k) == 0 ==>
            #[trigger] tsum(hits, p, s2, t) + hsum(l, s2, k) == 0,
        forall|s2: int| 0 <= s2 < len && #[trigger] idx0[s2] != 0u32 ==> (idx0[s2] as int) - 1 < ng && gsl0[idx0[s2] as int - 1] as int == s2,
        forall|g: int| 0 <= g < ng ==> (#[trigger] gsl0[g]) < len && idx0[gsl0[g] as int] as int == g + 1
            && gs0[g] as int == tsum(hits, p, gsl0[g] as int, t) + hsum(l, gsl0[g] as int, k),
    ensures
        forall|s2: int| 0 <= s2 < len ==> (#[trigger] idx1[s2] == 0u32) == (tcnt(hits, p, s2, t) + hcnt(l, s2, k + 1) == 0),
        forall|s2: int| 0 <= s2 < len && tcnt(hits, p, s2, t) + hcnt(l, s2, k + 1) == 0 ==>
            #[trigger] tsum(hits, p, s2, t) + hsum(l, s2, k + 1) == 0,
        forall|s2: int| 0 <= s2 < len && #[trigger] idx1[s2] != 0u32 ==> (idx1[s2] as int) - 1 < ng + 1 && gsl1[idx1[s2] as int - 1] as int == s2,
        forall|g: int| 0 <= g < ng + 1 ==> (#[trigger] gsl1[g]) < len && idx1[gsl1[g] as int] as int == g + 1
            && gs1[g] as int == tsum(hits, p, gsl1[g] as int, t) + hsum(l, gsl1[g] as int, k + 1),
{
    assert(tsum(hits, p, s, t) + hsum(l, s, k) == 0);
    assert forall|s2: int| 0 <= s2 < len implies (#[trigger] idx1[s2] == 0u32) == (tcnt(hits, p, s2, t) + hcnt(l, s2, k + 1) == 0) by {
        if s2 != s { assert(idx1[s2] == idx0[s2]); }
    }
    assert forall|s2: int| 0 <= s2 < len && tcnt(hits, p, s2, t) + hcnt(l, s2, k + 1) == 0 implies
        #[trigger] tsum(hits, p, s2, t) + hsum(l, s2, k + 1) == 0 by {
        if s2 != s { assert(tcnt(hits, p, s2, t) + hcnt(l, s2, k) == 0); }
    }
    assert forall|s2: int| 0 <= s2 < len && #[trigger] idx1[s2] != 0u32 implies (idx1[s2] as int) - 1 < ng + 1 && gsl1[idx1[s2] as int - 1] as int == s2 by {
        if s2 != s {
            assert(idx1[s2] == idx0[s2]);
            assert(idx0[s2] as int - 1 < ng);
        }
    }
    assert forall|g: int| 0 <= g < ng + 1 implies (#[trigger] gsl1[g]) < len && idx1[gsl1[g] as int] as int == g + 1
        && gs1[g] as int == tsum(hits, p, gsl1[g] as int, t) + hsum(l, gsl1[g] as int, k + 1) by {
        if g < ng {
            assert(gsl1[g] == gsl0[g] && gs1[g] == gs0[g]);
            let s2 = gsl0[g] as int;
            assert(idx0[s2] as int == g + 1);
            assert(s2 != s);
            assert(idx1[s2] == idx0[s2]);
        }
    }
}

/// A later hit of slot `s` adds to its group `g`.
proof fn agg_add(hits: Seq<HitOut>, l: PartHits, p: int, t: int, k: int, s: int, len: int, ng: int, g: int,
    idx: Seq<u32>, gsl: Seq<usize>, gs0: Seq<i128>, gs1: Seq<i128>, v: i128)
    requires
        0 <= s < len, 0 <= g < ng, ng <= gsl.len(), gsl.len() == gs0.len(), idx.len() == len,
        idx[s] as int == g + 1, gsl[g] as int == s,
        gs1 == gs0.update(g, (gs0[g] + v) as i128), gs0[g] + v == (gs0[g] + v) as i128,
        forall|s2: int| #[trigger] hcnt(l, s2, k) >= 0,
        forall|s2: int| #[trigger] tcnt(hits, p, s2, t) >= 0,
        hsum(l, s, k + 1) == hsum(l, s, k) + v, hcnt(l, s, k + 1) == hcnt(l, s, k) + 1,
        forall|s2: int| s2 != s ==> #[trigger] hsum(l, s2, k + 1) == hsum(l, s2, k) && hcnt(l, s2, k + 1) == hcnt(l, s2, k),
        forall|s2: int| 0 <= s2 < len ==> (#[trigger] idx[s2] == 0u32) == (tcnt(hits, p, s2, t) + hcnt(l, s2, k) == 0),
        forall|s2: int| 0 <= s2 < len && tcnt(hits, p, s2, t) + hcnt(l, s2, k) == 0 ==>
            #[trigger] tsum(hits, p, s2, t) + hsum(l, s2, k) == 0,
        forall|g2: int| 0 <= g2 < ng ==> (#[trigger] gsl[g2]) < len && idx[gsl[g2] as int] as int == g2 + 1
            && gs0[g2] as int == tsum(hits, p, gsl[g2] as int, t) + hsum(l, gsl[g2] as int, k),
    ensures
        forall|s2: int| 0 <= s2 < len ==> (#[trigger] idx[s2] == 0u32) == (tcnt(hits, p, s2, t) + hcnt(l, s2, k + 1) == 0),
        forall|s2: int| 0 <= s2 < len && tcnt(hits, p, s2, t) + hcnt(l, s2, k + 1) == 0 ==>
            #[trigger] tsum(hits, p, s2, t) + hsum(l, s2, k + 1) == 0,
        forall|g2: int| 0 <= g2 < ng ==> (#[trigger] gsl[g2]) < len && idx[gsl[g2] as int] as int == g2 + 1
            && gs1[g2] as int == tsum(hits, p, gsl[g2] as int, t) + hsum(l, gsl[g2] as int, k + 1),
{
    assert forall|s2: int| 0 <= s2 < len && tcnt(hits, p, s2, t) + hcnt(l, s2, k + 1) == 0 implies
        #[trigger] tsum(hits, p, s2, t) + hsum(l, s2, k + 1) == 0 by {
        if s2 != s { assert(tcnt(hits, p, s2, t) + hcnt(l, s2, k) == 0); }
    }
    assert forall|g2: int| 0 <= g2 < ng implies (#[trigger] gsl[g2]) < len && idx[gsl[g2] as int] as int == g2 + 1
        && gs1[g2] as int == tsum(hits, p, gsl[g2] as int, t) + hsum(l, gsl[g2] as int, k + 1) by {
        if g2 != g {
            assert(gs1[g2] == gs0[g2]);
            if gsl[g2] as int == s { assert(idx[s] as int == g2 + 1); }
        }
    }
}

/// The first hit of slot `s` opens group `ng`: the absolute sums.
proof fn agg_abs_new(hits: Seq<HitOut>, l: PartHits, p: int, t: int, k: int, s: int, len: int, ng: int,
    idx0: Seq<u32>, gsl0: Seq<usize>, ga0: Seq<i128>, ga1: Seq<i128>, a: i128)
    requires
        0 <= s < len, ng == gsl0.len(), ga0.len() == ng, idx0.len() == len, idx0[s] == 0u32,
        ga1 == ga0.push(a),
        forall|s2: int| #[trigger] hcnt(l, s2, k) >= 0,
        forall|s2: int| #[trigger] tcnt(hits, p, s2, t) >= 0,
        habs(l, s, k + 1) == habs(l, s, k) + a, hcnt(l, s, k + 1) == hcnt(l, s, k) + 1,
        forall|s2: int| s2 != s ==> #[trigger] habs(l, s2, k + 1) == habs(l, s2, k) && hcnt(l, s2, k + 1) == hcnt(l, s2, k),
        forall|s2: int| 0 <= s2 < len ==> (#[trigger] idx0[s2] == 0u32) == (tcnt(hits, p, s2, t) + hcnt(l, s2, k) == 0),
        forall|s2: int| 0 <= s2 < len && tcnt(hits, p, s2, t) + hcnt(l, s2, k) == 0 ==>
            #[trigger] tasum(hits, p, s2, t) + habs(l, s2, k) == 0,
        forall|g: int| 0 <= g < ng ==> (#[trigger] gsl0[g]) < len && idx0[gsl0[g] as int] as int == g + 1
            && ga0[g] as int == tasum(hits, p, gsl0[g] as int, t) + habs(l, gsl0[g] as int, k),
    ensures
        forall|s2: int| 0 <= s2 < len && tcnt(hits, p, s2, t) + hcnt(l, s2, k + 1) == 0 ==>
            #[trigger] tasum(hits, p, s2, t) + habs(l, s2, k + 1) == 0,
        forall|g: int| 0 <= g < ng + 1 ==> #[trigger] ga1[g] as int == tasum(hits, p, gsl0.push(s as usize)[g] as int, t)
            + habs(l, gsl0.push(s as usize)[g] as int, k + 1),
{
    let gsl1 = gsl0.push(s as usize);
    assert(tcnt(hits, p, s, t) + hcnt(l, s, k) == 0);
    assert(tasum(hits, p, s, t) + habs(l, s, k) == 0);
    assert forall|s2: int| 0 <= s2 < len && tcnt(hits, p, s2, t) + hcnt(l, s2, k + 1) == 0 implies
        #[trigger] tasum(hits, p, s2, t) + habs(l, s2, k + 1) == 0 by {
        if s2 != s { assert(tcnt(hits, p, s2, t) + hcnt(l, s2, k) == 0); }
    }
    assert forall|g: int| 0 <= g < ng + 1 implies #[trigger] ga1[g] as int == tasum(hits, p, gsl1[g] as int, t)
        + habs(l, gsl1[g] as int, k + 1) by {
        if g < ng {
            assert(gsl1[g] == gsl0[g] && ga1[g] == ga0[g]);
            let s2 = gsl0[g] as int;
            assert(idx0[s2] as int == g + 1);
            assert(s2 != s);
        } else {
            assert(gsl1[g] as int == s);
        }
    }
}

/// A later hit of slot `s` adds to its group `g`: the absolute sums.
proof fn agg_abs_add(hits: Seq<HitOut>, l: PartHits, p: int, t: int, k: int, s: int, len: int, ng: int, g: int,
    idx: Seq<u32>, gsl: Seq<usize>, ga0: Seq<i128>, ga1: Seq<i128>, a: i128)
    requires
        0 <= s < len, 0 <= g < ng, ng <= gsl.len(), gsl.len() == ga0.len(), idx.len() == len,
        idx[s] as int == g + 1, gsl[g] as int == s,
        ga1 == ga0.update(g, (ga0[g] + a) as i128), ga0[g] + a == (ga0[g] + a) as i128,
        forall|s2: int| #[trigger] hcnt(l, s2, k) >= 0,
        forall|s2: int| #[trigger] tcnt(hits, p, s2, t) >= 0,
        habs(l, s, k + 1) == habs(l, s, k) + a, hcnt(l, s, k + 1) == hcnt(l, s, k) + 1,
        forall|s2: int| s2 != s ==> #[trigger] habs(l, s2, k + 1) == habs(l, s2, k) && hcnt(l, s2, k + 1) == hcnt(l, s2, k),
        forall|s2: int| 0 <= s2 < len && tcnt(hits, p, s2, t) + hcnt(l, s2, k) == 0 ==>
            #[trigger] tasum(hits, p, s2, t) + habs(l, s2, k) == 0,
        forall|g2: int| 0 <= g2 < ng ==> (#[trigger] gsl[g2]) < len && idx[gsl[g2] as int] as int == g2 + 1
            && ga0[g2] as int == tasum(hits, p, gsl[g2] as int, t) + habs(l, gsl[g2] as int, k),
    ensures
        forall|s2: int| 0 <= s2 < len && tcnt(hits, p, s2, t) + hcnt(l, s2, k + 1) == 0 ==>
            #[trigger] tasum(hits, p, s2, t) + habs(l, s2, k + 1) == 0,
        forall|g2: int| 0 <= g2 < ng ==> #[trigger] ga1[g2] as int == tasum(hits, p, gsl[g2] as int, t) + habs(l, gsl[g2] as int, k + 1),
{
    assert forall|s2: int| 0 <= s2 < len && tcnt(hits, p, s2, t) + hcnt(l, s2, k + 1) == 0 implies
        #[trigger] tasum(hits, p, s2, t) + habs(l, s2, k + 1) == 0 by {
        if s2 != s { assert(tcnt(hits, p, s2, t) + hcnt(l, s2, k) == 0); }
    }
    assert forall|g2: int| 0 <= g2 < ng implies #[trigger] ga1[g2] as int == tasum(hits, p, gsl[g2] as int, t)
        + habs(l, gsl[g2] as int, k + 1) by {
        if g2 != g {
            assert(ga1[g2] == ga0[g2]);
            if gsl[g2] as int == s { assert(idx[s] as int == g2 + 1); }
        }
    }
}

/// A group of the partition (a slot with hits): its order and its final quantities.
proof fn lemma_group_final(hits: Seq<HitOut>, bounds: Seq<int>, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>,
    dl: int, p: int, s: int)
    requires
        scan_facts(sv, seg, dl), omap_ok(tabs, sh, sv, seg, dl), 0 <= p < sh.np, 0 <= s < sh.len,
        all_hits_ok(hits, bounds, tabs, sh, sv, seg, dl), tcnt(hits, p, s, hits.len() as int) > 0,
    ensures
        used(tabs[p]@, s),
        0 <= slot_row(tabs, p, s) < n_o(sv),
        part_of_row(sv, sh, slot_row(tabs, p, s)) == p,
        tsum(hits, p, s, hits.len() as int) == order_sum(sv, seg, dl, slot_row(tabs, p, s), 0, n_l(sv)),
        tcnt(hits, p, s, hits.len() as int) == order_count(sv, seg, dl, slot_row(tabs, p, s), 0, n_l(sv)),
        tasum(hits, p, s, hits.len() as int) == order_abs(sv, seg, dl, slot_row(tabs, p, s), 0, n_l(sv)),
{
    let nt = hits.len() as int;
    if !used(tabs[p]@, s) {
        lemma_tcnt_unused(hits, bounds, tabs, sh, sv, seg, dl, p, s, nt);
    }
    lemma_slot_part(tabs, sh, sv, seg, dl, p, s);
    lemma_tsum(hits, bounds, tabs, sh, sv, seg, dl, p, s, nt);
    assert(bounds[nt] == n_l(sv));
}

/// The groups listed by an aggregation task meet `agg_ok`.
proof fn lemma_agg_final(hits: Seq<HitOut>, bounds: Seq<int>, tabs: Seq<Vec<(i64, usize)>>, sh: KmShape, sv: StoresView, seg: Seq<u8>,
    dl: int, p: int, gj: Seq<usize>, gs: Seq<i128>, gsl: Seq<int>)
    requires
        scan_facts(sv, seg, dl), omap_ok(tabs, sh, sv, seg, dl), 0 <= p < sh.np,
        all_hits_ok(hits, bounds, tabs, sh, sv, seg, dl),
        gj.len() == gs.len(), gsl.len() == gj.len(),
        forall|g: int| 0 <= g < gj.len() ==> 0 <= #[trigger] gsl[g] < sh.len && used(tabs[p]@, gsl[g])
            && gj[g] as int == slot_row(tabs, p, gsl[g]) && tcnt(hits, p, gsl[g], hits.len() as int) > 0
            && gs[g] as int == tsum(hits, p, gsl[g], hits.len() as int)
            && tasum(hits, p, gsl[g], hits.len() as int) <= i128_max(),
        forall|g1: int, g2: int| 0 <= g1 < g2 < gj.len() ==> gsl[g1] != gsl[g2],
        forall|s2: int| 0 <= s2 < sh.len && #[trigger] tcnt(hits, p, s2, hits.len() as int) > 0 ==> exists|g: int| 0 <= g < gj.len() && gsl[g] == s2,
    ensures agg_ok(gj, gs, p, sh, sv, seg, dl),
{
    let nt = hits.len() as int;
    let t = tabs[p]@;
    assert(table_ok(t, p, sh.np as int, sh.len as int, ok(sv), ord_sel(sv, seg, dl), sh.seed));
    assert forall|g: int| 0 <= g < gj.len() implies (#[trigger] gj[g] as int) < n_o(sv)
        && order_count(sv, seg, dl, gj[g] as int, 0, n_l(sv)) > 0
        && gs[g] as int == order_sum(sv, seg, dl, gj[g] as int, 0, n_l(sv))
        && order_abs(sv, seg, dl, gj[g] as int, 0, n_l(sv)) <= i128_max()
        && part_of_row(sv, sh, gj[g] as int) == p by {
        lemma_group_final(hits, bounds, tabs, sh, sv, seg, dl, p, gsl[g]);
    }
    assert(gj.no_duplicates()) by {
        assert forall|g1: int, g2: int| 0 <= g1 < gj.len() && 0 <= g2 < gj.len() && g1 != g2 implies gj[g1] != gj[g2] by {
            if gj[g1] == gj[g2] {
                lemma_slot_injective(tabs, sh, sv, seg, dl, p, gsl[g1], p, gsl[g2]);
                if g1 < g2 { assert(gsl[g1] != gsl[g2]); } else { assert(gsl[g2] != gsl[g1]); }
            }
        }
    }
    assert forall|j: int| 0 <= j < n_o(sv) && #[trigger] order_count(sv, seg, dl, j, 0, n_l(sv)) > 0
        && part_of_row(sv, sh, j) == p implies gj.contains(j as usize) by {
        if !order_ok(sv, seg, dl, j) {
            lemma_order_not_ok(sv, seg, dl, j, 0, n_l(sv));
        }
        assert(ord_sel(sv, seg, dl)(j));
        assert(table_complete(t, p, sh.np as int, ok(sv), ord_sel(sv, seg, dl), ok(sv).len() as int, sh.seed));
        assert(table_has(t, ok(sv)[j]));
        let s = choose|s: int| 0 <= s < t.len() && #[trigger] used(t, s) && t[s].0 == ok(sv)[j];
        assert(ok(sv)[row_of(t, s)] == ok(sv)[j]);
        assert(row_of(t, s) == j);
        lemma_tsum(hits, bounds, tabs, sh, sv, seg, dl, p, s, nt);
        assert(bounds[nt] == n_l(sv));
        assert(tcnt(hits, p, s, nt) > 0);
        let g = choose|g: int| 0 <= g < gj.len() && gsl[g] == s;
        assert(gj[g] as int == j);
    }
}

impl WorkerTask for AggTask {
    type Output = AggOut;

    open spec fn pre(&self) -> bool {
        &&& scan_facts(self.sv@, self.seg@, self.dl@)
        &&& omap_ok(self.tabs@, self.sh, self.sv@, self.seg@, self.dl@)
        &&& self.p < self.sh.np
        &&& self.hits@.len() == self.nt
        &&& all_hits_ok(self.hits@, self.bounds@, self.tabs@, self.sh, self.sv@, self.seg@, self.dl@)
        &&& self.cap < 0xFFFF_FFFF
        &&& self.odate@ == od(self.sv@)
        &&& self.seg@ == seg_of(self.ps@) && self.dl@ == dl_of(self.ps@)
    }

    open spec fn post(&self, out: AggOut) -> bool {
        &&& out.ok ==> agg_out_ok(out, self.p as int, self.sh, self.sv@, self.ps@)
        &&& out.ovf ==> (out.om as int) < n_o(self.sv@) && order_ok(self.sv@, self.seg@, self.dl@, out.om as int)
                && order_abs(self.sv@, self.seg@, self.dl@, out.om as int, 0, n_l(self.sv@)) > i128_max()
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.sh.len as u64)
    }

    fn run(self) -> (out: AggOut) {
        let hits: &Vec<HitOut> = &*self.hits;
        let tabs: &Vec<Vec<(i64, usize)>> = &*self.tabs;
        let sh = self.sh;
        let len = sh.len;
        let p = self.p;
        let nt = self.nt;
        let cap = self.cap;
        let odate = self.odate;
        let ghost (sv, seg, dl, bounds, ps) = (self.sv@, self.seg@, self.dl@, self.bounds@, self.ps@);
        let ghost pi = p as int;
        let mut idx = fresh_u32(len);
        let mut gsl: Vec<usize> = Vec::with_capacity(cap);
        let mut gs: Vec<i128> = Vec::with_capacity(cap);
        let mut ga: Vec<i128> = Vec::with_capacity(cap);
        let mut ng: usize = 0;
        proof {
            lemma_bounds_upper(hits@, bounds, tabs@, sh, sv, seg, dl, 0);
        }
        // the hits of the partition's slots, task by task: a group per slot at its first hit
        let mut t: usize = 0;
        while t < nt
            invariant
                scan_facts(sv, seg, dl), omap_ok(tabs@, sh, sv, seg, dl), p < sh.np, len == sh.len, pi == p as int,
                hits@.len() == nt, all_hits_ok(hits@, bounds, tabs@, sh, sv, seg, dl),
                self.sv@ == sv, self.seg@ == seg, self.dl@ == dl,
                t <= nt, idx@.len() == len, gsl@.len() == ng, gs@.len() == ng, ga@.len() == ng, ng <= cap, cap < 0xFFFF_FFFF,
                forall|s2: int| 0 <= s2 < len ==> (#[trigger] idx@[s2] == 0u32) == (tcnt(hits@, pi, s2, t as int) == 0),
                forall|s2: int| 0 <= s2 < len && #[trigger] tcnt(hits@, pi, s2, t as int) == 0 ==> tsum(hits@, pi, s2, t as int) == 0,
                forall|s2: int| 0 <= s2 < len && tcnt(hits@, pi, s2, t as int) == 0 ==> #[trigger] tasum(hits@, pi, s2, t as int) == 0,
                forall|s2: int| 0 <= s2 < len && #[trigger] idx@[s2] != 0u32 ==> (idx@[s2] as int) - 1 < ng && gsl@[idx@[s2] as int - 1] as int == s2,
                forall|g: int| 0 <= g < ng ==> (#[trigger] gsl@[g]) < len && idx@[gsl@[g] as int] as int == g + 1
                    && gs@[g] as int == tsum(hits@, pi, gsl@[g] as int, t as int)
                    && ga@[g] as int == tasum(hits@, pi, gsl@[g] as int, t as int),
            decreases nt - t,
        {
            let l = &hits[t].parts[p];
            let n = l.hs.len();
            proof {
                assert(hits@[t as int].parts@[pi] == *l);
                assert(plist(hits@, pi, t as int) == *l);
                lemma_plist_ok(hits@, bounds, tabs@, sh, sv, seg, dl, pi, t as int);
                lemma_bounds_nonneg(hits@, bounds, tabs@, sh, sv, seg, dl, t + 1);
                lemma_bounds_nonneg(hits@, bounds, tabs@, sh, sv, seg, dl, t as int);
                assert(bounds[t as int] <= bounds[t + 1]);
            }
            let mut k: usize = 0;
            while k < n
                invariant
                    scan_facts(sv, seg, dl), p < sh.np, len == sh.len, pi == p as int, hits@.len() == nt, t < nt,
                    all_hits_ok(hits@, bounds, tabs@, sh, sv, seg, dl),
                    *l == plist(hits@, pi, t as int), n == plen(*l),
                    self.sv@ == sv, self.seg@ == seg, self.dl@ == dl,
                    part_hits_ok(*l, pi, tabs@, sh, sv, seg, dl, bounds[t as int], bounds[t + 1]),
                    omap_ok(tabs@, sh, sv, seg, dl),
                    0 <= bounds[t as int] <= bounds[t + 1] <= n_l(sv),
                    k <= n, idx@.len() == len, gsl@.len() == ng, gs@.len() == ng, ga@.len() == ng, ng <= cap, cap < 0xFFFF_FFFF,
                    forall|s2: int| 0 <= s2 < len ==> (#[trigger] idx@[s2] == 0u32)
                        == (tcnt(hits@, pi, s2, t as int) + hcnt(*l, s2, k as int) == 0),
                    forall|s2: int| 0 <= s2 < len && tcnt(hits@, pi, s2, t as int) + hcnt(*l, s2, k as int) == 0 ==>
                        #[trigger] tsum(hits@, pi, s2, t as int) + hsum(*l, s2, k as int) == 0,
                    forall|s2: int| 0 <= s2 < len && tcnt(hits@, pi, s2, t as int) + hcnt(*l, s2, k as int) == 0 ==>
                        #[trigger] tasum(hits@, pi, s2, t as int) + habs(*l, s2, k as int) == 0,
                    forall|s2: int| 0 <= s2 < len && #[trigger] idx@[s2] != 0u32 ==> (idx@[s2] as int) - 1 < ng && gsl@[idx@[s2] as int - 1] as int == s2,
                    forall|g: int| 0 <= g < ng ==> (#[trigger] gsl@[g]) < len && idx@[gsl@[g] as int] as int == g + 1
                        && gs@[g] as int == tsum(hits@, pi, gsl@[g] as int, t as int) + hsum(*l, gsl@[g] as int, k as int)
                        && ga@[g] as int == tasum(hits@, pi, gsl@[g] as int, t as int) + habs(*l, gsl@[g] as int, k as int),
                decreases n - k,
            {
                let s = l.hs[k];
                let v = l.hv[k];
                let a: i128 = if v < 0 { -v } else { v };
                proof {
                    assert(s < sh.len);
                    assert(-VWIDE <= v <= VWIDE);
                    assert(a as int == abs(v as int));
                    lemma_tasum_bound(hits@, bounds, tabs@, sh, sv, seg, dl, pi, s as int, t as int);
                    lemma_habs_bound(*l, s as int, k as int);
                    lemma_hcnt_nonneg(hits@, *l, pi, t as int, k as int);
                    assert(hsum(*l, s as int, k + 1) == hsum(*l, s as int, k as int) + l.hv@[k as int]);
                    assert(habs(*l, s as int, k + 1) == habs(*l, s as int, k as int) + a);
                    assert(hcnt(*l, s as int, k + 1) == hcnt(*l, s as int, k as int) + 1);
                    assert forall|s2: int| s2 != s as int implies #[trigger] hsum(*l, s2, k + 1) == hsum(*l, s2, k as int)
                        && hcnt(*l, s2, k + 1) == hcnt(*l, s2, k as int) && habs(*l, s2, k + 1) == habs(*l, s2, k as int) by {}
                }
                let x = idx[s];
                if x == 0 {
                    if ng >= cap {
                        return AggOut { top: top_new(Ghost(sv), Ghost(ps)), gj: Ghost(Seq::empty()), gs: Ghost(Seq::empty()), ok: false, ovf: false, om: 0 };
                    }
                    let ghost (idx0, gsl0, gs0, ga0) = (idx@, gsl@, gs@, ga@);
                    gsl.push(s);
                    gs.push(v);
                    ga.push(a);
                    crate::gendb_entry::work::put(&mut idx, s, (ng + 1) as u32);
                    proof {
                        agg_new_group(hits@, *l, pi, t as int, k as int, s as int, len as int, ng as int, idx0, idx@, gsl0, gsl@, gs0, gs@, v);
                        agg_abs_new(hits@, *l, pi, t as int, k as int, s as int, len as int, ng as int, idx0, gsl0, ga0, ga@, a);
                    }
                    ng = ng + 1;
                } else {
                    let g = (x - 1) as usize;
                    let y = gs[g];
                    let b = ga[g];
                    proof {
                        assert(gsl@[g as int] as int == s as int);
                        assert(b as int == tasum(hits@, pi, s as int, t as int) + habs(*l, s as int, k as int));
                        assert(-(b as int) <= y as int <= b as int);
                    }
                    if b > i128::MAX - a {
                        // the group's absolute sum so far passes `i128::MAX`: so does its order's over all rows
                        let tab = &tabs[p];
                        proof {
                            if !used(tabs@[pi]@, s as int) {
                                lemma_tcnt_unused(hits@, bounds, tabs@, sh, sv, seg, dl, pi, s as int, t as int);
                                lemma_hcnt_unused(*l, pi, tabs@, sh, sv, seg, dl, bounds[t as int], bounds[t + 1], s as int, k as int);
                            }
                            assert(table_ok(tab@, pi, sh.np as int, len as int, ok(sv), ord_sel(sv, seg, dl), sh.seed));
                        }
                        let om = tab[s].1 - 1;
                        proof {
                            let j = slot_row(tabs@, pi, s as int);
                            assert(om as int == j);
                            lemma_tsum(hits@, bounds, tabs@, sh, sv, seg, dl, pi, s as int, t as int);
                            lemma_hits_prefix(*l, pi, tabs@, sh, sv, seg, dl, bounds[t as int], bounds[t + 1], s as int, k + 1);
                            let e = nxt(*l, bounds[t + 1], k + 1);
                            lemma_order_split(sv, seg, dl, j, 0, bounds[t as int], e);
                            lemma_order_split(sv, seg, dl, j, 0, e, n_l(sv));
                            lemma_order_bounds(sv, seg, dl, j, e, n_l(sv));
                            assert(ord_sel(sv, seg, dl)(j));
                            assert(used(tabs@[pi]@, s as int));
                            assert(0 <= j < ok(sv).len());
                            assert(tasum(hits@, pi, s as int, t as int) == order_abs(sv, seg, dl, j, 0, bounds[t as int]));
                            assert(habs(*l, s as int, k + 1) == order_abs(sv, seg, dl, j, bounds[t as int], e));
                            assert(tasum(hits@, pi, s as int, t as int) + habs(*l, s as int, k + 1) > i128_max());
                            assert(order_abs(sv, seg, dl, j, 0, n_l(sv)) > i128_max());
                            assert(order_ok(sv, seg, dl, j));
                            assert((om as int) < n_o(sv));
                        }
                        return AggOut { top: top_new(Ghost(sv), Ghost(ps)), gj: Ghost(Seq::empty()), gs: Ghost(Seq::empty()), ok: false, ovf: true, om };
                    }
                    let ghost (idx0, gsl0, gs0, ga0) = (idx@, gsl@, gs@, ga@);
                    crate::gendb_entry::work::put(&mut gs, g, y + v);
                    crate::gendb_entry::work::put(&mut ga, g, b + a);
                    proof {
                        agg_add(hits@, *l, pi, t as int, k as int, s as int, len as int, ng as int, g as int, idx@, gsl@, gs0, gs@, v);
                        agg_abs_add(hits@, *l, pi, t as int, k as int, s as int, len as int, ng as int, g as int, idx@, gsl@, ga0, ga@, a);
                    }
                }
                k = k + 1;
            }
            proof {
                assert forall|s2: int| #[trigger] tsum(hits@, pi, s2, t + 1) == tsum(hits@, pi, s2, t as int) + hsum(*l, s2, n as int)
                    && tcnt(hits@, pi, s2, t + 1) == tcnt(hits@, pi, s2, t as int) + hcnt(*l, s2, n as int)
                    && tasum(hits@, pi, s2, t + 1) == tasum(hits@, pi, s2, t as int) + habs(*l, s2, n as int) by {}
                assert forall|s2: int| #[trigger] tasum(hits@, pi, s2, t + 1) == tasum(hits@, pi, s2, t as int) + habs(*l, s2, n as int)
                    && tcnt(hits@, pi, s2, t + 1) == tcnt(hits@, pi, s2, t as int) + hcnt(*l, s2, n as int) by {}
            }
            t = t + 1;
        }
        // the groups' facts
        let tab = &tabs[p];
        proof {
            assert(table_ok(tab@, pi, sh.np as int, len as int, ok(sv), ord_sel(sv, seg, dl), sh.seed));
            assert forall|g: int| 0 <= g < ng implies {
                &&& used(tab@, #[trigger] gsl@[g] as int)
                &&& 0 <= slot_row(tabs@, pi, gsl@[g] as int) < n_o(sv)
                &&& tcnt(hits@, pi, gsl@[g] as int, nt as int) > 0
                &&& gs@[g] as int == order_sum(sv, seg, dl, slot_row(tabs@, pi, gsl@[g] as int), 0, n_l(sv))
                &&& order_count(sv, seg, dl, slot_row(tabs@, pi, gsl@[g] as int), 0, n_l(sv)) > 0
                &&& tasum(hits@, pi, gsl@[g] as int, nt as int) <= i128_max()
            } by {
                assert(ga@[g] as int == tasum(hits@, pi, gsl@[g] as int, nt as int));
                assert(idx@[gsl@[g] as int] != 0u32);
                lemma_tcnt_nonneg1(hits@, pi, gsl@[g] as int, nt as int);
                lemma_group_final(hits@, bounds, tabs@, sh, sv, seg, dl, pi, gsl@[g] as int);
            }
        }
        // the top 10 of the groups (each group's order: its slot's row)
        let mut top = top_new(Ghost(sv), Ghost(ps));
        let ghost mut gjs: Seq<usize> = Seq::empty();
        let ghost mut gss: Seq<i128> = Seq::empty();
        let mut g: usize = 0;
        while g < ng
            invariant
                scan_facts(sv, seg, dl), omap_ok(tabs@, sh, sv, seg, dl), p < sh.np, len == sh.len, pi == p as int,
                *tab == tabs@[pi], odate@ == od(sv), seg == seg_of(ps), dl == dl_of(ps),
                table_ok(tab@, pi, sh.np as int, len as int, ok(sv), ord_sel(sv, seg, dl), sh.seed),
                g <= ng, idx@.len() == len, gsl@.len() == ng, gs@.len() == ng, gjs.len() == g, gss.len() == g,
                forall|g2: int| 0 <= g2 < ng ==> (#[trigger] gsl@[g2]) < len && idx@[gsl@[g2] as int] as int == g2 + 1,
                forall|g2: int| 0 <= g2 < ng ==> {
                    &&& used(tab@, #[trigger] gsl@[g2] as int)
                    &&& 0 <= slot_row(tabs@, pi, gsl@[g2] as int) < n_o(sv)
                    &&& tcnt(hits@, pi, gsl@[g2] as int, nt as int) > 0
                    &&& gs@[g2] as int == order_sum(sv, seg, dl, slot_row(tabs@, pi, gsl@[g2] as int), 0, n_l(sv))
                    &&& order_count(sv, seg, dl, slot_row(tabs@, pi, gsl@[g2] as int), 0, n_l(sv)) > 0
                    &&& tasum(hits@, pi, gsl@[g2] as int, nt as int) <= i128_max()
                },
                forall|g2: int| 0 <= g2 < g ==> #[trigger] gjs[g2] as int == slot_row(tabs@, pi, gsl@[g2] as int) && gss[g2] == gs@[g2],
                groups_final(gjs, gss, sv, ps),
                top_inv(top, gjs, gss, sv, ps),
            decreases ng - g,
        {
            let s = gsl[g];
            let x = tab[s].1 - 1;
            let v = gs[g];
            proof {
                assert(x as int == slot_row(tabs@, pi, s as int));
                let (gj1, gs1) = (gjs.push(x), gss.push(v));
                assert forall|a: int, b: int| 0 <= a < gj1.len() && 0 <= b < gj1.len() && a != b implies gj1[a] != gj1[b] by {
                    if gj1[a] == gj1[b] {
                        let (sa, sb) = (gsl@[a] as int, gsl@[b] as int);
                        assert(gj1[a] as int == slot_row(tabs@, pi, sa) && gj1[b] as int == slot_row(tabs@, pi, sb));
                        lemma_slot_injective(tabs@, sh, sv, seg, dl, pi, sa, pi, sb);
                        assert(idx@[sa] as int == a + 1 && idx@[sb] as int == b + 1);
                    }
                }
                assert forall|h: int| 0 <= h < gj1.len() implies #[trigger] gs1[h] as int == fin(sv, ps)(gj1[h] as int) by {
                    if h < g { assert(gj1[h] == gjs[h] && gs1[h] == gss[h]); }
                }
                assert forall|h: int| 0 <= h < gj1.len() implies (#[trigger] gj1[h] as int) < n_o(sv) by {
                    if h < g { assert(gj1[h] == gjs[h]); }
                }
            }
            top_step(&mut top, x, v, odate, Ghost(gjs), Ghost(gss), Ghost(sv), Ghost(ps));
            proof {
                gjs = gjs.push(x);
                gss = gss.push(v);
            }
            g = g + 1;
        }
        proof {
            let gsli = gsl@.map_values(|x: usize| x as int);
            assert forall|g2: int| 0 <= g2 < gjs.len() implies 0 <= #[trigger] gsli[g2] < sh.len && used(tabs@[pi]@, gsli[g2])
                && gjs[g2] as int == slot_row(tabs@, pi, gsli[g2]) && tcnt(hits@, pi, gsli[g2], nt as int) > 0
                && gss[g2] as int == tsum(hits@, pi, gsli[g2], nt as int)
                && tasum(hits@, pi, gsli[g2], nt as int) <= i128_max() by {
                assert(gsli[g2] == gsl@[g2] as int);
                lemma_group_final(hits@, bounds, tabs@, sh, sv, seg, dl, pi, gsl@[g2] as int);
            }
            assert forall|g1: int, g2: int| 0 <= g1 < g2 < gjs.len() implies gsli[g1] != gsli[g2] by {
                assert(gsli[g1] == gsl@[g1] as int && gsli[g2] == gsl@[g2] as int);
                if gsli[g1] == gsli[g2] {
                    assert(idx@[gsl@[g1] as int] as int == g1 + 1);
                }
            }
            assert forall|s2: int| 0 <= s2 < sh.len && #[trigger] tcnt(hits@, pi, s2, nt as int) > 0 implies
                exists|g2: int| 0 <= g2 < gjs.len() && gsli[g2] == s2 by {
                assert(idx@[s2] != 0u32);
                let g2 = idx@[s2] as int - 1;
                assert(gsli[g2] == gsl@[g2] as int);
            }
            lemma_agg_final(hits@, bounds, tabs@, sh, sv, seg, dl, pi, gjs, gss, gsli);
        }
        AggOut { top, gj: Ghost(gjs), gs: Ghost(gss), ok: true, ovf: false, om: 0 }
    }
}

// ------------------------------------------------------------------------------------------------ 5. combination

/// After partitions `0..p`: the candidates are the entries of their top 10s, and every hit order of those
/// partitions is a candidate or dominated by the witness (the best last entry of a full top 10).
pub open spec fn pcomb_inv(m: Comb, sv: StoresView, sh: KmShape, ps: Seq<Literal>, p: int) -> bool {
    &&& cand_ok(m, sv, seg_of(ps), dl_of(ps), ps)
    &&& forall|i: int| 0 <= i < m.c@.len() ==> 0 <= part_of_row(sv, sh, #[trigger] m.c@[i] as int) < p
    &&& forall|j: int| 0 <= j < n_o(sv) && #[trigger] order_count(sv, seg_of(ps), dl_of(ps), j, 0, n_l(sv)) > 0
            && part_of_row(sv, sh, j) < p ==> m.c@.contains(j as usize) || dominated(m, sv, ps, j)
}

/// Add the top 10 of partition `p` to the candidates and update the witness: `pcomb_inv` for `0..p + 1`.
fn pcomb_part(m: &mut Comb, has_w: &mut bool, wv: &mut i128, wd: &mut i32, o: &AggOut, odate: &[i32], Ghost(p): Ghost<int>,
    Ghost(sh): Ghost<KmShape>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    requires
        pcomb_inv(*old(m), sv, sh, ps, p), 0 <= p < sh.np, shape_ok(sh),
        old(m).wit@ == *old(has_w), *old(has_w) ==> old(m).wv@ == *old(wv) as int && old(m).wd@ == *old(wd) as int,
        agg_out_ok(*o, p, sh, sv, ps), odate@ == od(sv), n_o(sv) <= usize::MAX,
    ensures
        pcomb_inv(*final(m), sv, sh, ps, p + 1),
        final(m).wit@ == *final(has_w), *final(has_w) ==> final(m).wv@ == *final(wv) as int && final(m).wd@ == *final(wd) as int,
{
    let ghost (seg, dl) = (seg_of(ps), dl_of(ps));
    let ghost m0 = *m;
    let ghost (vf, df) = (fin(sv, ps), odf(sv));
    let ghost (gj, gs) = (o.gj@, o.gs@);
    let k = o.top.sel.len();
    let ghost (sel, ss, sd) = (o.top.sel@, o.top.ss@, o.top.sd@);
    proof {
        assert(top_invg(sel, ss, sd, gj, gs, vf, df));
        assert(agg_ok(gj, gs, p, sh, sv, seg, dl));
    }
    // the partition's entries become candidates
    let mut e: usize = 0;
    while e < k
        invariant
            k == sel.len(), e <= k, top_invg(sel, ss, sd, gj, gs, vf, df), agg_ok(gj, gs, p, sh, sv, seg, dl),
            groups_final(gj, gs, sv, ps), (vf, df) == (fin(sv, ps), odf(sv)), (seg, dl) == (seg_of(ps), dl_of(ps)),
            o.top.sel@ == sel, o.top.ss@ == ss, o.top.sd@ == sd, o.gj@ == gj, o.gs@ == gs, odate@ == od(sv),
            cand_ok(*m, sv, seg, dl, ps), pcomb_inv(m0, sv, sh, ps, p),
            m.wit == m0.wit, m.wv == m0.wv, m.wd == m0.wd, m.lw == m0.lw,
            m.c@ == m0.c@ + sel.subrange(0, e as int),
        decreases k - e,
    {
        let x = o.top.sel[e];
        let s = o.top.ss[e];
        proof {
            assert(among(gj, gj.len() as int, sel[e as int]));
            let h = choose|h: int| 0 <= h < gj.len() && gj[h] == x;
            assert(gs[h] as int == vf(x as int));
            lemma_sel_okg_at(vf, df, sel, ss, sd, e as int);
            assert(part_of_row(sv, sh, gj[h] as int) == p);
            assert(!m.c@.contains(x)) by {
                if m.c@.contains(x) {
                    let i = choose|i: int| 0 <= i < m.c@.len() && m.c@[i] == x;
                    if i < m0.c@.len() {
                        assert(m.c@[i] == m0.c@[i]);
                        assert(part_of_row(sv, sh, m0.c@[i] as int) < p);
                    } else {
                        assert(m.c@[i] == sel[i - m0.c@.len()]);
                        assert(sel.no_duplicates());
                    }
                }
            }
        }
        comb_add(m, x, s, odate, Ghost(sv), Ghost(seg), Ghost(dl), Ghost(ps));
        proof {
            assert(sel.subrange(0, e + 1) =~= sel.subrange(0, e as int).push(x));
            assert(m.c@ =~= m0.c@ + sel.subrange(0, e + 1));
        }
        e = e + 1;
    }
    let ghost m1 = *m;
    proof {
        assert(sel.subrange(0, k as int) =~= sel);
        assert forall|j: usize| #[trigger] sel.contains(j) implies m1.c@.contains(j) by {
            let a = choose|a: int| 0 <= a < sel.len() && sel[a] == j;
            assert(m1.c@[m0.c@.len() + a] == j);
        }
    }
    // the witness: the best last entry of a full top 10
    if k == 10 {
        let lv = o.top.ss[9];
        let ld = o.top.sd[9];
        if !*has_w || better(lv, ld, *wv, *wd) {
            *has_w = true;
            *wv = lv;
            *wd = ld;
            m.wit = Ghost(true);
            m.wv = Ghost(lv as int);
            m.wd = Ghost(ld as int);
            m.lw = Ghost(sel);
            proof {
                assert forall|a: int| 0 <= a < 10 implies m.c@.contains(#[trigger] m.lw@[a])
                    && row_cmp(fin(sv, ps)(m.lw@[a] as int), odf(sv)(m.lw@[a] as int), m.wv@, m.wd@) <= 0 by {
                    assert(sel.contains(sel[a]));
                    lemma_sel_okg_at(vf, df, sel, ss, sd, a);
                    if a < 9 {
                        assert(row_cmp(ss[a] as int, sd[a] as int, ss[9] as int, sd[9] as int) <= 0);
                    }
                }
            }
        }
    }
    proof {
        // the old witness sorts no earlier than the new one
        assert(m0.wit@ ==> m.wit@ && row_cmp(m.wv@, m.wd@, m0.wv@, m0.wd@) <= 0) by {
            if m0.wit@ && (m.wv@ != m0.wv@ || m.wd@ != m0.wd@) {
                lemma_row_cmp_facts(ss[9] as int, sd[9] as int, m0.wv@, m0.wd@, 0, 0);
            }
        }
        // a full top's last entry sorts no earlier than the witness
        assert(k == 10 ==> m.wit@ && row_cmp(m.wv@, m.wd@, ss[9] as int, sd[9] as int) <= 0) by {
            if k == 10 && (m.wv@ != ss[9] as int || m.wd@ != sd[9] as int) {
                lemma_row_cmp_facts(ss[9] as int, sd[9] as int, m.wv@, m.wd@, 0, 0);
            }
        }
        assert forall|i: int| 0 <= i < m.c@.len() implies 0 <= part_of_row(sv, sh, #[trigger] m.c@[i] as int) < p + 1 by {
            if i < m0.c@.len() {
                assert(m.c@[i] == m0.c@[i]);
            } else {
                let a = i - m0.c@.len();
                assert(m.c@[i] == sel[a]);
                assert(among(gj, gj.len() as int, sel[a]));
                let h = choose|h: int| 0 <= h < gj.len() && gj[h] == sel[a];
            }
        }
        assert forall|j: int| 0 <= j < n_o(sv) && #[trigger] order_count(sv, seg_of(ps), dl_of(ps), j, 0, n_l(sv)) > 0
            && part_of_row(sv, sh, j) < p + 1 implies m.c@.contains(j as usize) || dominated(*m, sv, ps, j) by {
            if part_of_row(sv, sh, j) < p {
                if m0.c@.contains(j as usize) {
                    let i = choose|i: int| 0 <= i < m0.c@.len() && m0.c@[i] == j as usize;
                    assert(m.c@[i] == j as usize);
                } else {
                    assert(dominated(m0, sv, ps, j));
                    lemma_row_cmp_facts(m.wv@, m.wd@, m0.wv@, m0.wd@, vf(j), df(j));
                }
            } else {
                assert(gj.contains(j as usize));
                let h = choose|h: int| 0 <= h < gj.len() && gj[h] == j as usize;
                if sel.contains(j as usize) {
                    assert(m1.c@.contains(j as usize));
                } else {
                    assert(k == 10);
                    assert(row_cmp(ss.last() as int, sd.last() as int, gs[h] as int, df(gj[h] as int)) <= 0);
                    assert(gs[h] as int == vf(j));
                    lemma_row_cmp_facts(m.wv@, m.wd@, ss[9] as int, sd[9] as int, vf(j), df(j));
                }
            }
        }
    }
}

/// The partitions' top 10s combined: the top 10 groups.
fn part_combine(aouts: &Vec<AggOut>, odate: &'static [i32], Ghost(sh): Ghost<KmShape>, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: (Vec<usize>, Vec<i128>))
    requires
        scan_facts(sv, seg_of(ps), dl_of(ps)), odate@ == od(sv), n_o(sv) <= usize::MAX, shape_ok(sh),
        aouts@.len() == sh.np,
        forall|p: int| 0 <= p < sh.np ==> agg_out_ok(#[trigger] aouts@[p], p, sh, sv, ps),
    ensures fast_ok(r.0@, r.1@, sv, ps),
{
    let ghost (seg, dl) = (seg_of(ps), dl_of(ps));
    let mut m = comb_new(Ghost(sv), Ghost(seg), Ghost(dl), Ghost(ps));
    proof {
        assert(order_count(sv, seg, dl, m.cj as int, 0, 0) == 0);
        assert(!m.open);
    }
    proof {
        lemma_part_range(sh.np as int);
    }
    let mut has_w = false;
    let mut wv: i128 = 0;
    let mut wd: i32 = 0;
    let np = aouts.len();
    let mut p: usize = 0;
    while p < np
        invariant
            np == sh.np, shape_ok(sh), aouts@.len() == np, p <= np, odate@ == od(sv), n_o(sv) <= usize::MAX,
            forall|q: int| 0 <= q < sh.np ==> agg_out_ok(#[trigger] aouts@[q], q, sh, sv, ps),
            pcomb_inv(m, sv, sh, ps, p as int),
            m.wit@ == has_w, has_w ==> m.wv@ == wv as int && m.wd@ == wd as int,
        decreases np - p,
    {
        pcomb_part(&mut m, &mut has_w, &mut wv, &mut wd, &aouts[p], odate, Ghost(p as int), Ghost(sh), Ghost(sv), Ghost(ps));
        p = p + 1;
    }
    proof {
        lemma_part_range(sh.np as int);
        assert forall|j: int| 0 <= j < n_o(sv) && #[trigger] order_count(sv, seg, dl, j, 0, n_l(sv)) > 0 implies
            order_abs(sv, seg, dl, j, 0, n_l(sv)) <= i128_max() by {
            let q = part_of_row(sv, sh, j);
            assert(agg_out_ok(aouts@[q], q, sh, sv, ps));
            let gj = aouts@[q].gj@;
            assert(gj.contains(j as usize));
            let g = choose|g: int| 0 <= g < gj.len() && gj[g] == j as usize;
            assert(gj[g] as int == j);
        }
        assert(abs_capped(sv, seg, dl));
        assert forall|j: int| 0 <= j < n_o(sv) && #[trigger] order_count(sv, seg, dl, j, 0, n_l(sv)) > 0 implies
            m.c@.contains(j as usize) || dominated(m, sv, ps, j) by {
            assert(part_of_row(sv, sh, j) < sh.np);
        }
        lemma_comb_final(m, sv, seg, dl, ps);
    }
    (m.top.sel, m.top.ss)
}

/// The answer when no order qualifies: no group.
fn no_groups(Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: (Vec<usize>, Vec<i128>))
    requires scan_facts(sv, seg_of(ps), dl_of(ps)), n_o(sv) <= usize::MAX, none_qualify(sv, seg_of(ps), dl_of(ps), 0, n_o(sv)),
    ensures fast_ok(r.0@, r.1@, sv, ps),
{
    let ghost (seg, dl) = (seg_of(ps), dl_of(ps));
    let m = comb_new(Ghost(sv), Ghost(seg), Ghost(dl), Ghost(ps));
    proof {
        assert forall|j: int| 0 <= j < n_o(sv) implies #[trigger] order_count(sv, seg, dl, j, 0, n_l(sv)) == 0 by {
            assert(!order_ok(sv, seg, dl, j));
            lemma_order_not_ok(sv, seg, dl, j, 0, n_l(sv));
        }
        assert(abs_capped(sv, seg, dl));
        lemma_comb_final(m, sv, seg, dl, ps);
    }
    (m.top.sel, m.top.ss)
}

/// The answer when no order has a hit: no group.
pub fn no_groups_cnt(Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: (Vec<usize>, Vec<i128>))
    requires
        scan_facts(sv, seg_of(ps), dl_of(ps)), n_o(sv) <= usize::MAX,
        forall|j: int| 0 <= j < n_o(sv) ==> #[trigger] order_count(sv, seg_of(ps), dl_of(ps), j, 0, n_l(sv)) == 0,
    ensures fast_ok(r.0@, r.1@, sv, ps),
{
    let ghost (seg, dl) = (seg_of(ps), dl_of(ps));
    let m = comb_new(Ghost(sv), Ghost(seg), Ghost(dl), Ghost(ps));
    proof {
        assert(abs_capped(sv, seg, dl));
        lemma_comb_final(m, sv, seg, dl, ps);
    }
    (m.top.sel, m.top.ss)
}

// ------------------------------------------------------------------------------------------------ the path

/// Lineitem rows per probe task at least, and probe tasks per worker at most (a task per range balances rows of
/// uneven cost: many hits, long probes).
pub const PROBE_MIN_ROWS: usize = 65536;
pub const PROBE_TASKS_PER_WORKER: usize = 4;

/// The general path's outcome.
pub enum GenOut {
    /// The top 10 groups.
    Top(Vec<usize>, Vec<i128>),
    /// A qualifying order whose group's absolute sum passes `i128::MAX` (the statement's capacity).
    Over(usize),
    /// A check failed: no answer.
    NoAnswer,
}

/// The general path: the top 10 groups when every check held.
pub fn general_pass(c: ScanCols, cs: Arc<CustSet>, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(seg): Ghost<Seq<u8>>, Ghost(dl): Ghost<int>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<GenOut, WorkerFailure>)
    requires
        scan_cols_ok(c, sv, seg, dl), cs_ok(*cs, sv, seg), 1 <= workers <= MAX_WORKERS,
        seg == seg_of(ps), dl == dl_of(ps), n_o(sv) <= usize::MAX,
    ensures
        r matches Ok(GenOut::Top(sel, ss)) ==> fast_ok(sel@, ss@, sv, ps),
        r matches Ok(GenOut::Over(m)) ==> (m as int) < n_o(sv) && order_ok(sv, seg, dl, m as int)
            && order_abs(sv, seg, dl, m as int, 0, n_l(sv)) > i128_max(),
{
    let ghost keys = ok(sv);
    let ghost sel = ord_sel(sv, seg, dl);
    // 1. the qualifying orders, 2. the orders map
    let no = c.no;
    let (bits, any, cnt) = match ord_bits(c, cs, workers, dispatch, Ghost(sv), Ghost(seg), Ghost(dl)) {
        Ok(Some(b)) => b,
        Ok(None) => { return Ok(GenOut::NoAnswer); },
        Err(e) => { return Err(e); },
    };
    if !any {
        let (sel, ss) = no_groups(Ghost(sv), Ghost(ps));
        return Ok(GenOut::Top(sel, ss));
    }
    let nw = bits.len();
    if nw > usize::MAX / 64 {
        return Ok(GenOut::NoAnswer);
    }
    proof {
        assert(sel_bits_ok(bits@, nw as int, no as int, sel)) by {
            assert forall|r: int| 0 <= r < no implies #[trigger] word_bit(bits@, r) == sel(r) by {}
        }
    }
    // a small set of qualifying orders gets a pre-filter on the raw key bits (no hash for most rows)
    let (pre, pmask, use_pre) = pre_for(c, &bits, cnt, Ghost(sv), Ghost(seg), Ghost(dl));
    let pre = Arc::new(pre);
    let (tabs, filts, sh) = match km_build_bits(c.okey, no, Arc::new(bits), nw, workers, if cnt > usize::MAX as u64 { usize::MAX } else { cnt as usize }, dispatch, Ghost(sel)) {
        Ok(Some(x)) => x,
        Ok(None) => { return Ok(GenOut::NoAnswer); },
        Err(e) => { return Err(e); },
    };
    let np = sh.np;
    if np == 0 || np > nw + 64 { // the partition count within its bound (holds by km_ok; the check also fixes the hot tasks' code layout)
        return Ok(GenOut::NoAnswer);
    }
    assert(omap_ok(tabs@, sh, sv, seg, dl));
    let filts = Arc::new(filts);
    let tabs = Arc::new(tabs);
    // 3. lineitem probes
    let nl = c.nl;
    let want = nl / PROBE_MIN_ROWS + 1;
    let ntp = if want < PROBE_TASKS_PER_WORKER * workers { want } else { PROBE_TASKS_PER_WORKER * workers };
    let q = nl / ntp;
    let rm = nl % ntp;
    let mut ptasks: Vec<ProbeTask> = Vec::new();
    let mut lo: usize = 0;
    let mut k: usize = 0;
    while k < ntp
        invariant
            scan_cols_ok(c, sv, seg, dl), omap_ok(tabs@, sh, sv, seg, dl),
            km_ok(tabs@, filts@, sh, ok(sv), ord_sel(sv, seg, dl)), pre_ok(pre@, pmask, sv, seg, dl),
            1 <= ntp, k <= ntp, nl == c.nl, q == nl / ntp, rm == nl % ntp,
            ptasks@.len() == k, np == sh.np,
            lo == split_at(nl as int, ntp as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] ptasks@[t]).pre()
                && ptasks@[t].sv@ == sv && ptasks@[t].seg@ == seg && ptasks@[t].dl@ == dl && ptasks@[t].sh == sh
                && ptasks@[t].tabs@ == tabs@ && ptasks@[t].filts@ == filts@
                && ptasks@[t].lo == split_at(nl as int, ntp as int, t)
                && ptasks@[t].hi == split_at(nl as int, ntp as int, t + 1),
        decreases ntp - k,
    {
        proof { lemma_split(nl as int, ntp as int, k as int); }
        let hi = lo + q + if k < rm { 1 } else { 0 };
        let task = ProbeTask {
            cols: c, tabs: tabs.clone(), filts: filts.clone(), sh, pre: pre.clone(), pmask, use_pre, lo, hi,
            sv: Ghost(sv), seg: Ghost(seg), dl: Ghost(dl),
        };
        ptasks.push(task);
        lo = hi;
        k = k + 1;
    }
    let ghost ptasks0 = ptasks@;
    let houts = match fork_join(dispatch, ptasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let mut t: usize = 0;
    while t < houts.len()
        invariant t <= houts@.len(), forall|u: int| 0 <= u < t ==> (#[trigger] houts@[u]).ok,
        decreases houts@.len() - t,
    {
        if !houts[t].ok {
            return Ok(GenOut::NoAnswer);
        }
        t = t + 1;
    }
    let ghost lbounds = Seq::new((ntp + 1) as nat, |t: int| split_at(nl as int, ntp as int, t));
    proof {
        lemma_split(nl as int, ntp as int, 0);
        assert(lbounds[houts@.len() as int] == nl as int) by {
            lemma_split(nl as int, ntp as int, (ntp - 1) as int);
        }
        assert forall|u: int| 0 <= u < houts@.len() implies lbounds[u] <= #[trigger] lbounds[u + 1] by {
            lemma_split(nl as int, ntp as int, u);
        }
        assert forall|u: int| 0 <= u < houts@.len() implies hits_ok(#[trigger] houts@[u], tabs@, sh, sv, seg, dl, lbounds[u], lbounds[u + 1]) by {
            assert(ptasks0[u].post(houts@[u]));
        }
    }
    let nh = houts.len();
    // the hits of each partition bound its groups
    let mut caps: Vec<usize> = vec![0usize; np];
    let mut t: usize = 0;
    while t < nh
        invariant t <= nh, nh == houts@.len(), caps@.len() == np,
        decreases nh - t,
    {
        let o = &houts[t];
        let mut q: usize = 0;
        while q < np
            invariant q <= np, caps@.len() == np,
            decreases np - q,
        {
            if q < o.parts.len() {
                let a = caps[q];
                let b = o.parts[q].hs.len();
                caps[q] = if a > usize::MAX - b { usize::MAX } else { a + b };
            }
            q = q + 1;
        }
        t = t + 1;
    }
    let houts = Arc::new(houts);
    // 4. groups per partition
    let mut atasks: Vec<AggTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            np == sh.np, p <= np, atasks@.len() == p, caps@.len() == np,
            scan_cols_ok(c, sv, seg, dl), omap_ok(tabs@, sh, sv, seg, dl), houts@.len() == nh,
            all_hits_ok(houts@, lbounds, tabs@, sh, sv, seg, dl), seg == seg_of(ps), dl == dl_of(ps),
            forall|t: int| 0 <= t < p ==> (#[trigger] atasks@[t]).pre() && atasks@[t].p == t && atasks@[t].sh == sh
                && atasks@[t].sv@ == sv && atasks@[t].seg@ == seg && atasks@[t].dl@ == dl && atasks@[t].ps@ == ps,
        decreases np - p,
    {
        // a group per used slot at most, and at most one per hit
        let cap = if caps[p] < sh.len { caps[p] } else { sh.len };
        if cap >= 0xFFFF_FFFF {
            return Ok(GenOut::NoAnswer);
        }
        let task = AggTask {
            hits: houts.clone(), nt: nh, bounds: Ghost(lbounds), tabs: tabs.clone(), sh, p, cap, odate: c.odate,
            sv: Ghost(sv), seg: Ghost(seg), dl: Ghost(dl), ps: Ghost(ps),
        };
        atasks.push(task);
        p = p + 1;
    }
    let ghost atasks0 = atasks@;
    let aouts = match fork_join(dispatch, atasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost aouts0 = aouts@;
    proof {
        assert forall|v: int| 0 <= v < np implies #[trigger] atasks0[v].post(aouts0[v]) && atasks0[v].sv@ == sv
            && atasks0[v].seg@ == seg && atasks0[v].dl@ == dl by {}
    }
    let mut u: usize = 0;
    while u < np
        invariant
            u <= np, aouts@ == aouts0, aouts0.len() == np, atasks0.len() == np, forall|v: int| 0 <= v < u ==> (#[trigger] aouts0[v]).ok,
            forall|v: int| 0 <= v < np ==> #[trigger] atasks0[v].post(aouts0[v]) && atasks0[v].sv@ == sv
                && atasks0[v].seg@ == seg && atasks0[v].dl@ == dl,
        decreases np - u,
    {
        if aouts[u].ovf {
            proof { assert(atasks0[u as int].post(aouts0[u as int])); }
            return Ok(GenOut::Over(aouts[u].om));
        }
        if !aouts[u].ok {
            return Ok(GenOut::NoAnswer);
        }
        u = u + 1;
    }
    proof {
        assert forall|v: int| 0 <= v < np implies agg_out_ok(#[trigger] aouts0[v], v, sh, sv, ps) by {
            assert(atasks0[v].post(aouts0[v]));
            assert(aouts0[v].ok);
        }
    }
    // 5. the top 10 of the partitions' top 10s
    let (sel, ss) = part_combine(&aouts, c.odate, Ghost(sh), Ghost(sv), Ghost(ps));
    Ok(GenOut::Top(sel, ss))
}

} // verus!
