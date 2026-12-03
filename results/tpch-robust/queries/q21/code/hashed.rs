//! The general path: the counts of the selected suppliers for lineitem and orders rows in any order, by hashing the
//! order keys. Used when the run scan's result cannot be: a scan stopped at too many descending key pairs, or the
//! check that no key lies in two sorted segments fails or exceeds its budget (`plan::finish_counts`).
//!
//! Row `i` waits for its supplier exactly when it is late, its order has two different suppliers, and no two of the
//! order's late rows have different suppliers (`lemma_row_term`). So per order key `K` it suffices to know a supplier
//! of the order and whether another one occurs (`seen`, `s0`, `multi`), the same over its late rows (`hasl`, `l0`,
//! `lmulti`), and whether an `F` order has key `K` (`fl`). The phases (each a `fork_join`; row ranges `split` evenly,
//! order keys spread over a power of two of partitions by `part`):
//! 1. `CandTask` per lineitem range: the candidate rows (late, with a selected supplier; ascending, with the supplier's
//!    compact index) and their keys per partition; the keys only shape the key sets, no proof depends on them;
//! 2. `BuildTask` per partition: a key set (`keymap::key_set`: hashed, or sorted when the keys cluster under the hash)
//!    of its candidate keys and its filter (`KeyFilter`);
//! 3. `EntTask` per lineitem range: per partition, the rows whose key passes that partition's filter, as (key,
//!    supplier, late) entries with their row numbers (ghost; `ents_ok`: every row whose key is in the set is one);
//!    `OrdTask` per orders range: the keys of the `F` orders that pass the filter (`ords_ok`);
//! 4. `FoldTask` per partition: each entry's slot by `find` in that partition's set only (cache-local), and the state
//!    per slot (`pst_ok`: over every lineitem and orders row of the slot's key);
//! 5. `CountTask` per lineitem range: per candidate row, its term from its order's state (`row_term`). A candidate
//!    whose key is in no set gets its term from the definitions, by a scan of all lineitem rows (`plan::others`) and
//!    of all orders rows (`order_f_slow`); a set leaves a key out only if the sort of `keymap::sorted_map` misplaces
//!    it (the order of that sort is not proved). Rows between candidates add nothing; the range counts add up in
//!    range order.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::stores::StoresView;
use crate::agent::cols::*;
use crate::agent::nf::*;
use crate::agent::scan::*;
use crate::agent::common::keymap::*;
use crate::agent::common::zeroed::*;
use crate::agent::agg::{parts_ok, lemma_parts_ranges};
use crate::agent::common::bits64::*;
use crate::agent::common::segmask::lemma_clear_bit;
use crate::agent::plan::others;

verus! {

// ------------------------------------------------------------------------------------------------ partitions, ranges

/// The multiplier of the partition hash (odd; independent of `keymap::MULT`).
pub const PMULT: u64 = 0xD6E8_FEB8_6659_FD93;

/// The partition of key `k` among `pm + 1` (a power of two).
pub open spec fn part_of(pm: u64, k: u64) -> int { ((k.wrapping_mul(PMULT) >> 40u64) & pm) as int }

#[inline(always)]
pub fn part(pm: u64, k: u64) -> (r: usize)
    requires pm < 0x10000,
    ensures r as int == part_of(pm, k), r <= pm,
    no_unwind
{
    let x = k.wrapping_mul(PMULT) >> 40u64;
    proof { assert(x & pm <= pm) by (bit_vector); }
    (x & pm) as usize
}

/// `b` splits `[0, n)` into `nt` ascending ranges `[b[t], b[t + 1])`.
pub open spec fn bnd_ok(b: Seq<usize>, nt: int, n: int) -> bool {
    &&& b.len() == nt + 1
    &&& b[0] == 0
    &&& b[nt] == n
    &&& forall|t: int| 0 <= t < nt ==> b[t] <= #[trigger] b[t + 1]
    &&& forall|t: int| 0 <= t <= nt ==> #[trigger] b[t] <= n
}

/// `nt` ranges of about equal size.
pub fn split(n: usize, nt: usize) -> (b: Vec<usize>)
    requires 1 <= nt <= 0x10000,
    ensures bnd_ok(b@, nt as int, n as int),
{
    let chunk = n / nt;
    let mut b: Vec<usize> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            1 <= nt <= 0x10000, chunk == n / nt, t <= nt, b@.len() == t,
            forall|u: int| 0 <= u < t ==> #[trigger] b@[u] == u * chunk,
            t * chunk <= n,
        decreases nt - t,
    {
        proof {
            assert((t + 1) * chunk <= nt * chunk) by (nonlinear_arith) requires t + 1 <= nt, chunk >= 0;
            assert(nt * chunk <= n) by (nonlinear_arith) requires chunk == n / nt, nt >= 1;
        }
        b.push(t * chunk);
        t = t + 1;
    }
    b.push(n);
    proof {
        assert forall|u: int| 0 <= u < nt implies b@[u] <= #[trigger] b@[u + 1] by {
            if u + 1 < nt {
                assert(u * chunk <= (u + 1) * chunk) by (nonlinear_arith) requires chunk >= 0, u >= 0;
            } else {
                assert(u * chunk <= nt * chunk) by (nonlinear_arith) requires chunk >= 0, u < nt;
                assert(nt * chunk <= n) by (nonlinear_arith) requires chunk == n / nt, nt >= 1;
            }
        }
        assert forall|u: int| 0 <= u <= nt implies #[trigger] b@[u] <= n by {
            if u < nt {
                assert(u * chunk <= nt * chunk) by (nonlinear_arith) requires chunk >= 0, u < nt;
                assert(nt * chunk <= n) by (nonlinear_arith) requires chunk == n / nt, nt >= 1;
            }
        }
    }
    b
}

// ------------------------------------------------------------------------------------------------ the order facts

/// Row `j` counts for key `kk` among the done rows (all rows, or late rows only when `lt`).
pub open spec fn inq(sv: StoresView, done: spec_fn(int) -> bool, kk: i64, lt: bool, j: int) -> bool {
    0 <= j < n_l(sv) && done(j) && lk(sv)[j] == kk && (!lt || late(sv, j))
}

/// The state (`seen`, `s0`, `multi`) of key `kk` over the done rows: `seen` when there is one, `s0` the supplier of
/// one, and `multi` exactly when two of them have different suppliers.
pub open spec fn facts(sv: StoresView, done: spec_fn(int) -> bool, kk: i64, lt: bool, seen: bool, s0: i64, multi: bool) -> bool {
    &&& forall|j: int| #[trigger] inq(sv, done, kk, lt, j) ==> seen
    &&& seen ==> exists|j: int| #[trigger] inq(sv, done, kk, lt, j) && ls(sv)[j] == s0
    &&& seen && !multi ==> forall|j: int| #[trigger] inq(sv, done, kk, lt, j) ==> ls(sv)[j] == s0
    &&& multi ==> exists|j1: int, j2: int| #[trigger] inq(sv, done, kk, lt, j1) && #[trigger] inq(sv, done, kk, lt, j2)
            && ls(sv)[j1] != ls(sv)[j2]
}

/// No done row: the empty state.
pub proof fn lemma_facts_empty(sv: StoresView, done: spec_fn(int) -> bool, kk: i64, lt: bool, s0: i64)
    requires forall|j: int| 0 <= j < n_l(sv) ==> !#[trigger] done(j),
    ensures facts(sv, done, kk, lt, false, s0, false),
{
    assert forall|j: int| #[trigger] inq(sv, done, kk, lt, j) implies false by {}
}

/// The facts depend only on the done rows of key `kk`.
pub proof fn lemma_facts_ext(sv: StoresView, d1: spec_fn(int) -> bool, d2: spec_fn(int) -> bool, kk: i64, lt: bool,
    seen: bool, s0: i64, multi: bool)
    requires
        facts(sv, d1, kk, lt, seen, s0, multi),
        forall|j: int| 0 <= j < n_l(sv) && #[trigger] lk(sv)[j] == kk && (!lt || late(sv, j)) ==> d1(j) == d2(j),
    ensures facts(sv, d2, kk, lt, seen, s0, multi),
{
    assert forall|j: int| #[trigger] inq(sv, d1, kk, lt, j) == inq(sv, d2, kk, lt, j) by {
        if 0 <= j < n_l(sv) && lk(sv)[j] == kk && (!lt || late(sv, j)) { assert(d1(j) == d2(j)); }
    }
    assert forall|j: int| #[trigger] inq(sv, d2, kk, lt, j) implies seen by { assert(inq(sv, d1, kk, lt, j)); }
    if seen && !multi {
        assert forall|j: int| #[trigger] inq(sv, d2, kk, lt, j) implies ls(sv)[j] == s0 by { assert(inq(sv, d1, kk, lt, j)); }
    }
    if seen {
        let j = choose|j: int| #[trigger] inq(sv, d1, kk, lt, j) && ls(sv)[j] == s0;
        assert(inq(sv, d2, kk, lt, j));
    }
    if multi {
        let (j1, j2) = choose|j1: int, j2: int| #[trigger] inq(sv, d1, kk, lt, j1) && #[trigger] inq(sv, d1, kk, lt, j2)
            && ls(sv)[j1] != ls(sv)[j2];
        assert(inq(sv, d2, kk, lt, j1) && inq(sv, d2, kk, lt, j2));
    }
}

/// One more done row `r` (of key `kk`, and late when `lt`) with supplier `s`: the state after `step`.
pub open spec fn step_seen(seen: bool) -> bool { true }

pub proof fn lemma_facts_step(sv: StoresView, d1: spec_fn(int) -> bool, d2: spec_fn(int) -> bool, kk: i64, lt: bool,
    seen: bool, s0: i64, multi: bool, r: int)
    requires
        facts(sv, d1, kk, lt, seen, s0, multi),
        forall|j: int| #[trigger] d2(j) == (d1(j) || j == r),
        0 <= r < n_l(sv),
    ensures
        !(lk(sv)[r] == kk && (!lt || late(sv, r))) ==> facts(sv, d2, kk, lt, seen, s0, multi),
        lk(sv)[r] == kk && (!lt || late(sv, r)) && !seen ==> facts(sv, d2, kk, lt, true, ls(sv)[r], false),
        lk(sv)[r] == kk && (!lt || late(sv, r)) && seen ==>
            facts(sv, d2, kk, lt, true, s0, multi || ls(sv)[r] != s0),
{
    let hit = lk(sv)[r] == kk && (!lt || late(sv, r));
    assert forall|j: int| #[trigger] inq(sv, d2, kk, lt, j) == (inq(sv, d1, kk, lt, j) || (j == r && hit)) by {}
    if !hit {
        lemma_facts_ext(sv, d1, d2, kk, lt, seen, s0, multi);
    } else if !seen {
        assert(inq(sv, d2, kk, lt, r));
        assert forall|j: int| #[trigger] inq(sv, d2, kk, lt, j) implies ls(sv)[j] == ls(sv)[r] by {
            if j != r { assert(inq(sv, d1, kk, lt, j)); }
        }
    } else {
        let j0 = choose|j: int| #[trigger] inq(sv, d1, kk, lt, j) && ls(sv)[j] == s0;
        assert(inq(sv, d2, kk, lt, j0));
        let m2 = multi || ls(sv)[r] != s0;
        if multi {
            let (j1, j2) = choose|j1: int, j2: int| #[trigger] inq(sv, d1, kk, lt, j1) && #[trigger] inq(sv, d1, kk, lt, j2)
                && ls(sv)[j1] != ls(sv)[j2];
            assert(inq(sv, d2, kk, lt, j1) && inq(sv, d2, kk, lt, j2));
        } else if ls(sv)[r] != s0 {
            assert(inq(sv, d2, kk, lt, r));
        } else {
            assert forall|j: int| #[trigger] inq(sv, d2, kk, lt, j) implies ls(sv)[j] == s0 by {
                if j != r { assert(inq(sv, d1, kk, lt, j)); }
            }
        }
    }
}

/// All rows done.
pub open spec fn all_rows() -> spec_fn(int) -> bool { |j: int| true }

/// An `F` order among the done orders rows has key `kk`.
pub open spec fn fdone(sv: StoresView, done: spec_fn(int) -> bool, kk: i64) -> bool {
    exists|o: int| 0 <= o < n_o(sv) && done(o) && #[trigger] ok(sv)[o] == kk && fstat(sv, o)
}

/// The term of a late row `i` of key `kk` with the complete state of `kk`.
pub proof fn lemma_row_term(sv: StoresView, kk: i64, i: int, v: int, seen: bool, s0: i64, multi: bool, hasl: bool, l0: i64,
    lmulti: bool, fl: bool)
    requires
        sv_facts(sv), 0 <= i < n_l(sv), lk(sv)[i] == kk, late(sv, i), ls(sv)[i] as int == v,
        facts(sv, all_rows(), kk, false, seen, s0, multi),
        facts(sv, all_rows(), kk, true, hasl, l0, lmulti),
        fl == fdone(sv, all_rows(), kk),
    ensures lterm(sv, v, i) == if multi && !lmulti && fl { 1nat } else { 0nat },
{
    let d = all_rows();
    assert(inq(sv, d, kk, false, i));
    assert(inq(sv, d, kk, true, i));
    lemma_ofs_fdone(sv, kk);
    // EXISTS: another supplier in the order exactly when `multi`
    if multi {
        let (j1, j2) = choose|j1: int, j2: int| #[trigger] inq(sv, d, kk, false, j1) && #[trigger] inq(sv, d, kk, false, j2)
            && ls(sv)[j1] != ls(sv)[j2];
        if ls(sv)[j1] != ls(sv)[i] { assert(other_at(sv, i, j1)); } else { assert(other_at(sv, i, j2)); }
        assert(ex2(sv, i));
    } else {
        assert forall|j: int| 0 <= j < n_l(sv) implies !#[trigger] other_at(sv, i, j) by {
            if lk(sv)[j] == lk(sv)[i] { assert(inq(sv, d, kk, false, j)); }
        }
        assert(!ex2(sv, i));
    }
    // NOT EXISTS: a late row of another supplier exactly when `lmulti`
    if lmulti {
        let (j1, j2) = choose|j1: int, j2: int| #[trigger] inq(sv, d, kk, true, j1) && #[trigger] inq(sv, d, kk, true, j2)
            && ls(sv)[j1] != ls(sv)[j2];
        if ls(sv)[j1] != ls(sv)[i] { assert(other_at(sv, i, j1) && late(sv, j1)); } else { assert(other_at(sv, i, j2) && late(sv, j2)); }
        assert(ex3(sv, i));
    } else {
        assert forall|j: int| 0 <= j < n_l(sv) implies !(#[trigger] other_at(sv, i, j) && late(sv, j)) by {
            if lk(sv)[j] == lk(sv)[i] && late(sv, j) { assert(inq(sv, d, kk, true, j)); }
        }
        assert(!ex3(sv, i));
    }
}

/// The weight of key `kk` is 1 exactly when an `F` order has it.
pub proof fn lemma_ofs_fdone(sv: StoresView, kk: i64)
    requires sv_facts(sv),
    ensures ofs(sv, kk as int) == if fdone(sv, all_rows(), kk) { 1nat } else { 0nat },
{
    let d = all_rows();
    if fdone(sv, d, kk) {
        let o = choose|o: int| 0 <= o < n_o(sv) && d(o) && #[trigger] ok(sv)[o] == kk && fstat(sv, o);
        lemma_ofs_found(sv, kk as int, o);
    } else {
        assert forall|o: int| 0 <= o < n_o(sv) implies !#[trigger] ohit(sv, kk as int, o) by {
            if ohit(sv, kk as int, o) { assert(d(o) && ok(sv)[o] == kk && fstat(sv, o)); }
        }
        lemma_ocnt_zero(sv, kk as int, n_o(sv));
    }
}

/// No orders row among the first `n` is an `F` order of key `k`: count 0.
pub proof fn lemma_ocnt_zero(sv: StoresView, k: int, n: int)
    requires 0 <= n <= n_o(sv), forall|o: int| 0 <= o < n ==> !#[trigger] ohit(sv, k, o),
    ensures ocnt(sv, k, n) == 0,
    decreases n,
{
    if n > 0 { lemma_ocnt_zero(sv, k, n - 1); }
}

/// The done rows of a fold: every row before `b`, and the first `e` rows of the list `rs`.
pub open spec fn done_upto(b: int, rs: Seq<int>, e: int) -> spec_fn(int) -> bool {
    |j: int| j < b || exists|x: int| 0 <= x < e && rs[x] == j
}

/// An `F` order of key `kk` among the done rows, after one more done row `r`.
pub proof fn lemma_fdone_step(sv: StoresView, d1: spec_fn(int) -> bool, d2: spec_fn(int) -> bool, kk: i64, r: int)
    requires forall|j: int| #[trigger] d2(j) == (d1(j) || j == r), 0 <= r < n_o(sv),
    ensures
        fdone(sv, d2, kk) == (fdone(sv, d1, kk) || (ok(sv)[r] == kk && fstat(sv, r))),
{
    if fdone(sv, d1, kk) {
        let o = choose|o: int| 0 <= o < n_o(sv) && d1(o) && #[trigger] ok(sv)[o] == kk && fstat(sv, o);
        assert(d2(o));
    }
    if ok(sv)[r] == kk && fstat(sv, r) { assert(d2(r)); }
    if fdone(sv, d2, kk) {
        let o = choose|o: int| 0 <= o < n_o(sv) && d2(o) && #[trigger] ok(sv)[o] == kk && fstat(sv, o);
        if o != r { assert(d1(o)); }
    }
}

/// `fdone` depends only on the done orders rows of key `kk`.
pub proof fn lemma_fdone_ext(sv: StoresView, d1: spec_fn(int) -> bool, d2: spec_fn(int) -> bool, kk: i64)
    requires forall|o: int| 0 <= o < n_o(sv) && ok(sv)[o] == kk ==> d1(o) == d2(o),
    ensures fdone(sv, d1, kk) == fdone(sv, d2, kk),
{
    if fdone(sv, d1, kk) {
        let o = choose|o: int| 0 <= o < n_o(sv) && d1(o) && #[trigger] ok(sv)[o] == kk && fstat(sv, o);
        assert(d2(o));
    }
    if fdone(sv, d2, kk) {
        let o = choose|o: int| 0 <= o < n_o(sv) && d2(o) && #[trigger] ok(sv)[o] == kk && fstat(sv, o);
        assert(d1(o));
    }
}

// ------------------------------------------------------------------------------------------------ 1. candidates

/// The candidate rows `rows` of `[lo, hi)` (ascending) with compact supplier indices `cis`: each is late with that
/// selected supplier, and every late row of `[lo, hi)` with a selected supplier is one.
pub open spec fn cand_ok(sv: StoresView, m: SupMap, lo: int, hi: int, rows: Seq<usize>, cis: Seq<usize>) -> bool {
    &&& rows.len() == cis.len()
    &&& forall|e: int| 0 <= e < rows.len() ==> lo <= #[trigger] rows[e] < hi
    &&& forall|e: int, f: int| 0 <= e < f < rows.len() ==> #[trigger] rows[e] < #[trigger] rows[f]
    &&& forall|e: int| 0 <= e < rows.len() ==> late(sv, #[trigger] rows[e] as int) && cis[e] < m.nsel
            && ckey(m, cis[e] as int) == ls(sv)[rows[e] as int] as int
    &&& forall|j: int| lo <= j < hi && late(sv, j) && !unsel(m, ls(sv)[j] as int)
            ==> exists|e: int| 0 <= e < rows.len() && #[trigger] rows[e] == j
}

/// The late masks `lms` of the windows of 64 rows from `lo` (bit `u` of `lms[t]`: row `lo + 64t + u` is late) cover
/// `[lo, hi)`.
pub open spec fn lm_ok(sv: StoresView, lo: int, hi: int, lms: Seq<u64>) -> bool {
    &&& lo + 64 * lms.len() >= hi
    &&& forall|t: int, u: u64| 0 <= t < lms.len() && u < 64 && lo + 64 * t + u < hi
            ==> #[trigger] bit(lms[t], u) == late(sv, lo + 64 * t + u)
}

pub struct CandTask {
    pub c: Cols,
    pub m: Arc<SupMap>,
    pub lo: usize,
    pub hi: usize,
    pub pm: u64,
    pub sv: Ghost<StoresView>,
}

/// The candidate keys per partition (they only shape the key sets), the candidate rows, and the late masks of the
/// range (read again by the entries pass instead of the two date columns).
pub struct CandOut {
    pub keys: Vec<Vec<u64>>,
    pub rows: Vec<usize>,
    pub cis: Vec<usize>,
    pub lms: Vec<u64>,
}

impl WorkerTask for CandTask {
    type Output = CandOut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& sup_ok(*self.m, self.sv@)
        &&& self.lo <= self.hi <= self.c.nl
        &&& self.pm < 0x10000
    }

    open spec fn post(&self, out: CandOut) -> bool {
        &&& out.keys@.len() == self.pm + 1
        &&& cand_ok(self.sv@, *self.m, self.lo as int, self.hi as int, out.rows@, out.cis@)
        &&& lm_ok(self.sv@, self.lo as int, self.hi as int, out.lms@)
    }

    fn declared_rows(&self) -> (u64, u64) { (self.lo as u64, self.hi as u64) }

    fn run(self) -> (out: CandOut) {
        let CandTask { c, m, lo, hi, pm, sv } = self;
        let ghost sv = sv@;
        let np = (pm + 1) as usize;
        let mut keys: Vec<Vec<u64>> = Vec::new();
        let mut p: usize = 0;
        while p < np
            invariant p <= np, keys@.len() == p,
            decreases np - p,
        {
            keys.push(Vec::new());
            p = p + 1;
        }
        let mr: &SupMap = &*m;
        let mut rows: Vec<usize> = Vec::new();
        let mut cis: Vec<usize> = Vec::new();
        let mut lms: Vec<u64> = Vec::new();
        // windows of 64 rows: the late rows as one mask (a simple loop the compiler vectorizes), then per late row
        // the supplier test (rarely true): no branch on the coin flip of lateness
        let mut p: usize = lo;
        while p < hi
            invariant
                cols_ok(c, sv), sup_ok(*mr, sv), lo <= p <= hi, hi <= c.nl, pm < 0x10000, np == pm + 1,
                keys@.len() == np,
                cand_ok(sv, *mr, lo as int, p as int, rows@, cis@),
                forall|e: int| 0 <= e < rows@.len() ==> #[trigger] rows@[e] < p,
                lo + 64 * lms@.len() >= p, p < hi ==> p == lo + 64 * lms@.len(),
                forall|t: int, u: u64| 0 <= t < lms@.len() && u < 64 && lo + 64 * t + u < p
                    ==> #[trigger] bit(lms@[t], u) == late(sv, lo + 64 * t + u),
            decreases hi - p,
        {
            let w: usize = if hi - p < 64 { hi - p } else { 64 };
            let lm = late_mask(&c, p, w, Ghost(sv));
            let sm = sel_mask(&c, mr, p, w, Ghost(sv));
            let cm = lm & sm;
            proof {
                assert forall|u: u64| u < 64 implies #[trigger] bit(cm, u) == (bit(lm, u) && bit(sm, u)) by {
                    lemma_bit_and(lm, sm, u);
                }
            }
            let ghost lms0 = lms@;
            lms.push(lm);
            proof {
                assert forall|t: int, u: u64| 0 <= t < lms@.len() && u < 64 && lo + 64 * t + u < p + w
                    implies #[trigger] bit(lms@[t], u) == late(sv, lo + 64 * t + u) by {
                    if t < lms0.len() {
                        assert(lms@[t] == lms0[t]);
                        if lo + 64 * t + u >= p { assert(t >= lms0.len()); }
                    } else {
                        assert(t == lms0.len());
                        assert(lms@[t] == lm);
                    }
                }
            }
            let mut fr: u64 = cm;
            let ghost mut pos: int = 0;
            while fr != 0
                invariant
                    cols_ok(c, sv), sup_ok(*mr, sv), lo <= p, p + w <= hi, hi <= c.nl, 1 <= w <= 64, pm < 0x10000,
                    np == pm + 1, keys@.len() == np,
                    forall|u: u64| u < 64 ==> #[trigger] bit(lm, u) == (u < w && late(sv, p + u)),
                    forall|u: u64| u < w && !#[trigger] bit(sm, u) ==> unsel(*mr, ls(sv)[p + u] as int),
                    forall|u: u64| u < 64 ==> #[trigger] bit(cm, u) == (bit(lm, u) && bit(sm, u)),
                    0 <= pos <= w,
                    forall|u: u64| u < 64 ==> #[trigger] bit(fr, u) == (bit(cm, u) && u >= pos),
                    cand_ok(sv, *mr, lo as int, p + pos, rows@, cis@),
                    forall|e: int| 0 <= e < rows@.len() ==> #[trigger] rows@[e] < p + pos,
                    lo + 64 * lms@.len() >= p + w, p + w < hi ==> p + w == lo + 64 * lms@.len(),
                    forall|t: int, u: u64| 0 <= t < lms@.len() && u < 64 && lo + 64 * t + u < p + w
                        ==> #[trigger] bit(lms@[t], u) == late(sv, lo + 64 * t + u),
                decreases 64 - pos,
            {
                let u = low_bit(fr, &mr.tab);
                let j = p + u as usize;
                proof {
                    assert(bit(cm, u));
                    assert(bit(lm, u));
                    // the rows from `pos` up to `u` are not late or have no selected supplier
                    assert forall|i: int| p + pos <= i < j implies !late(sv, i) || unsel(*mr, ls(sv)[i] as int) by {
                        let x = (i - p) as u64;
                        assert(!bit(fr, x));
                        assert(!bit(cm, x));
                    }
                    lemma_cand_skip(sv, *mr, lo as int, p + pos, j as int, rows@, cis@);
                }
                let ghost (rows0, cis0) = (rows@, cis@);
                let v = c.ls[j];
                let mut hit = false;
                // the window's mask has tested the bitmap or the key filter: look the key up
                match lookup(mr, v, Ghost(sv)) {
                    Some(ci) => {
                        let k = c.lk[j] as u64;
                        let q = part(pm, k);
                        keys[q].push(k);
                        rows.push(j);
                        cis.push(ci);
                        hit = true;
                    },
                    None => {},
                }
                proof {
                    if hit {
                        lemma_cand_push(sv, *mr, lo as int, j, rows0, cis0, rows@, cis@);
                    } else {
                        lemma_cand_skip(sv, *mr, lo as int, j as int, j + 1, rows@, cis@);
                    }
                    lemma_clear_bit(fr, u, u);
                }
                let ghost fr0 = fr;
                fr = fr & !(1u64 << u);
                proof {
                    assert forall|x: u64| x < 64 implies #[trigger] bit(fr, x) == (bit(cm, x) && x >= u + 1) by {
                        lemma_clear_bit(fr0, u, x);
                        if x >= pos && x < u { assert(!bit(fr0, x)); }
                    }
                    pos = u + 1;
                }
            }
            proof {
                assert forall|i: int| p + pos <= i < p + w implies !late(sv, i) || unsel(*mr, ls(sv)[i] as int) by {
                    let x = (i - p) as u64;
                    lemma_bit_zero(x);
                    assert(!bit(fr, x));
                    assert(!bit(cm, x));
                }
                lemma_cand_skip(sv, *mr, lo as int, p + pos, p + w, rows@, cis@);
            }
            p = p + w;
        }
        CandOut { keys, rows, cis, lms }
    }
}

/// The late rows of the window `[p, p + w)` as a mask (bit `u`: row `p + u`).
#[inline(always)]
fn late_mask(c: &Cols, p: usize, w: usize, Ghost(sv): Ghost<StoresView>) -> (lm: u64)
    requires cols_ok(*c, sv), 1 <= w <= 64, p + w <= c.nl,
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(lm, u) == (u < w && late(sv, p + u)),
    no_unwind
{
    let (_, lc1) = c.lc.split_at(p);
    let (lcw, _) = lc1.split_at(w);
    let (_, lr1) = c.lr.split_at(p);
    let (lrw, _) = lr1.split_at(w);
    proof {
        assert(lcw@ =~= lc(sv).subrange(p as int, p + w));
        assert(lrw@ =~= lr(sv).subrange(p as int, p + w));
    }
    let mut lm: u64 = 0;
    let mut t: usize = 0;
    proof { assert forall|u: u64| u < 64 implies !#[trigger] bit(lm, u) by { lemma_bit_zero(u); } }
    while t < w
        invariant
            1 <= w <= 64, lcw@.len() == w, lrw@.len() == w,
            lcw@ == lc(sv).subrange(p as int, p + w), lrw@ == lr(sv).subrange(p as int, p + w),
            t <= w,
            forall|u: u64| u < 64 ==> #[trigger] bit(lm, u) == (u < t && lrw@[u as int] > lcw@[u as int]),
        decreases w - t,
    {
        let b: u64 = if lrw[t] > lcw[t] { 1 } else { 0 };
        let ghost lm0 = lm;
        lm = lm | (b << (t as u64));
        proof {
            assert forall|u: u64| u < 64 implies #[trigger] bit(lm, u) == (u < t + 1 && lrw@[u as int] > lcw@[u as int]) by {
                lemma_bit_or(lm0, b, t as u64, u);
            }
        }
        t = t + 1;
    }
    proof {
        assert forall|u: u64| u < 64 implies #[trigger] bit(lm, u) == (u < w && late(sv, p + u)) by {
            if u < w { assert(lrw@[u as int] == lr(sv)[p + u] && lcw@[u as int] == lc(sv)[p + u]); }
        }
    }
    lm
}

/// Rows `[x, y)` without a late row of a selected supplier extend the candidate list's range.
proof fn lemma_cand_skip(sv: StoresView, m: SupMap, lo: int, x: int, y: int, rows: Seq<usize>, cis: Seq<usize>)
    requires
        cand_ok(sv, m, lo, x, rows, cis), lo <= x <= y,
        forall|e: int| 0 <= e < rows.len() ==> #[trigger] rows[e] < x,
        forall|j: int| x <= j < y ==> !late(sv, j) || unsel(m, ls(sv)[j] as int),
    ensures
        cand_ok(sv, m, lo, y, rows, cis),
        forall|e: int| 0 <= e < rows.len() ==> #[trigger] rows[e] < y,
{
    assert forall|j: int| lo <= j < y && late(sv, j) && !unsel(m, ls(sv)[j] as int)
        implies exists|e: int| 0 <= e < rows.len() && #[trigger] rows[e] == j by {
        if j >= x { assert(!late(sv, j) || unsel(m, ls(sv)[j] as int)); }
    }
}

/// The late row `j` of a selected supplier joins the candidate list.
proof fn lemma_cand_push(sv: StoresView, m: SupMap, lo: int, j: usize, rows0: Seq<usize>, cis0: Seq<usize>, rows: Seq<usize>,
    cis: Seq<usize>)
    requires
        cand_ok(sv, m, lo, j as int, rows0, cis0), lo <= j,
        forall|e: int| 0 <= e < rows0.len() ==> #[trigger] rows0[e] < j,
        rows == rows0.push(j), cis.len() == cis0.len() + 1,
        forall|e: int| 0 <= e < cis0.len() ==> #[trigger] cis[e] == cis0[e],
        late(sv, j as int), cis[cis0.len() as int] < m.nsel, ckey(m, cis[cis0.len() as int] as int) == ls(sv)[j as int] as int,
    ensures
        cand_ok(sv, m, lo, j + 1, rows, cis),
        forall|e: int| 0 <= e < rows.len() ==> #[trigger] rows[e] < j + 1,
{
    let n0 = rows0.len() as int;
    assert forall|e: int, f: int| 0 <= e < f < rows.len() implies #[trigger] rows[e] < #[trigger] rows[f] by {
        if f < n0 { assert(rows[e] == rows0[e] && rows[f] == rows0[f]); } else { assert(rows[e] == rows0[e]); assert(rows[f] == j); }
    }
    assert forall|e: int| 0 <= e < rows.len() implies late(sv, #[trigger] rows[e] as int) && cis[e] < m.nsel
        && ckey(m, cis[e] as int) == ls(sv)[rows[e] as int] as int by {
        if e < n0 { assert(rows[e] == rows0[e] && cis[e] == cis0[e]); }
    }
    assert forall|i: int| lo <= i < j + 1 && late(sv, i) && !unsel(m, ls(sv)[i] as int)
        implies exists|e: int| 0 <= e < rows.len() && #[trigger] rows[e] == i by {
        if i < j {
            let e = choose|e: int| 0 <= e < rows0.len() && #[trigger] rows0[e] == i;
            assert(rows[e] == i);
        } else {
            assert(rows[n0] == j);
        }
    }
    assert forall|e: int| 0 <= e < rows.len() implies #[trigger] rows[e] < j + 1 by {
        if e < n0 { assert(rows[e] == rows0[e]); }
    }
}


// ------------------------------------------------------------------------------------------------ 2. key sets

/// One partition's key set and its filter.
pub struct PMap {
    pub km: KeyMap,
    pub kf: KeyFilter,
}

pub open spec fn pmap_ok(pmap: PMap) -> bool { km_ok(pmap.km) && filt_ok(pmap.kf, pmap.km) }

pub open spec fn maps_ok(maps: Seq<PMap>, pm: u64) -> bool {
    &&& maps.len() == pm + 1
    &&& pm < 0x10000
    &&& forall|p: int| 0 <= p <= pm ==> pmap_ok(#[trigger] maps[p])
}

pub struct BuildTask {
    pub cands: Arc<Vec<CandOut>>,
    pub p: usize,
    pub pm: u64,
}

impl WorkerTask for BuildTask {
    type Output = PMap;

    open spec fn pre(&self) -> bool {
        &&& self.p <= self.pm
        &&& forall|t: int| 0 <= t < self.cands@.len() ==> (#[trigger] self.cands@[t]).keys@.len() == self.pm + 1
    }

    open spec fn post(&self, out: PMap) -> bool { pmap_ok(out) }

    fn declared_rows(&self) -> (u64, u64) { (self.p as u64, (self.p as u64).wrapping_add(1)) }

    fn run(self) -> (out: PMap) {
        let BuildTask { cands, p, pm } = self;
        let cs: &Vec<CandOut> = &*cands;
        let nt = cs.len();
        let mut total: usize = 0;
        let mut t: usize = 0;
        while t < nt
            invariant
                nt == cs@.len(), t <= nt, p <= pm, total <= 0x1000_0000,
                forall|u: int| 0 <= u < nt ==> (#[trigger] cs@[u]).keys@.len() == pm + 1,
            decreases nt - t,
        {
            let n = cs[t].keys[p].len();
            total = if n < 0x1000_0000 - total { total + n } else { 0x1000_0000 };
            t = t + 1;
        }
        let mut all: Vec<u64> = Vec::new();
        let mut t: usize = 0;
        while t < nt
            invariant
                nt == cs@.len(), t <= nt, p <= pm,
                forall|u: int| 0 <= u < nt ==> (#[trigger] cs@[u]).keys@.len() == pm + 1,
            decreases nt - t,
        {
            let ks: &Vec<u64> = &cs[t].keys[p];
            let mut e: usize = 0;
            while e < ks.len()
                invariant e <= ks@.len(),
                decreases ks@.len() - e,
            {
                all.push(ks[e]);
                e = e + 1;
            }
            t = t + 1;
        }
        let km = key_set(&all);
        let kf = filter_of(&km, total);
        PMap { km, kf }
    }
}

// ------------------------------------------------------------------------------------------------ 3. entries

/// A lineitem row whose key passed its partition's filter: key, supplier, lateness.
#[derive(Clone, Copy)]
pub struct Ent {
    pub key: i64,
    pub sup: i64,
    pub late: bool,
}

/// The entries `es` (rows `rs`) of partition `p` for the lineitem rows `[lo, hi)`: each is a row of the range in
/// partition `p`, and every row of the range whose key is in partition `p`'s set is one.
pub open spec fn ents_ok(sv: StoresView, km: KeyMap, pm: u64, p: int, lo: int, hi: int, es: Seq<Ent>, rs: Seq<int>) -> bool {
    &&& es.len() == rs.len()
    &&& forall|e: int| 0 <= e < es.len() ==> lo <= #[trigger] rs[e] < hi
    &&& forall|e: int| 0 <= e < es.len() ==> ent_row(sv, pm, p, #[trigger] es[e], rs[e])
    &&& forall|j: int| lo <= j < hi && part_of(pm, lk(sv)[j] as u64) == p && km_has(km, lk(sv)[j] as u64)
            ==> exists|e: int| 0 <= e < rs.len() && #[trigger] rs[e] == j
}

/// Entry `x` is lineitem row `r` (of partition `p`).
pub open spec fn ent_row(sv: StoresView, pm: u64, p: int, x: Ent, r: int) -> bool {
    &&& x.key == lk(sv)[r]
    &&& part_of(pm, lk(sv)[r] as u64) == p
    &&& x.sup == ls(sv)[r]
    &&& x.late == late(sv, r)
}

/// The `F` orders entries `es` (keys; orders rows `rs`) of partition `p` for the orders rows `[lo, hi)`.
pub open spec fn ords_ok(sv: StoresView, km: KeyMap, pm: u64, p: int, lo: int, hi: int, es: Seq<i64>, rs: Seq<int>) -> bool {
    &&& es.len() == rs.len()
    &&& forall|e: int| 0 <= e < es.len() ==> lo <= #[trigger] rs[e] < hi
    &&& forall|e: int| 0 <= e < es.len() ==> #[trigger] es[e] == ok(sv)[rs[e]] && fstat(sv, rs[e])
    &&& forall|o: int| lo <= o < hi && fstat(sv, o) && part_of(pm, ok(sv)[o] as u64) == p && km_has(km, ok(sv)[o] as u64)
            ==> exists|e: int| 0 <= e < rs.len() && #[trigger] rs[e] == o
}

pub struct EntTask {
    pub c: Cols,
    pub maps: Arc<Vec<PMap>>,
    pub cands: Arc<Vec<CandOut>>,
    pub t: usize,
    pub lo: usize,
    pub hi: usize,
    pub pm: u64,
    pub sv: Ghost<StoresView>,
}

pub struct EntOut {
    pub es: Vec<Vec<Ent>>,
    pub rs: Ghost<Seq<Seq<int>>>,
}

pub open spec fn ent_out_ok(sv: StoresView, maps: Seq<PMap>, pm: u64, lo: int, hi: int, out: EntOut) -> bool {
    &&& out.es@.len() == pm + 1
    &&& out.rs@.len() == pm + 1
    &&& forall|p: int| 0 <= p <= pm ==> ents_ok(sv, maps[p].km, pm, p, lo, hi, (#[trigger] out.es@[p])@, out.rs@[p])
}

impl WorkerTask for EntTask {
    type Output = EntOut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& maps_ok(self.maps@, self.pm)
        &&& self.lo <= self.hi <= self.c.nl
        &&& self.t < self.cands@.len()
        &&& lm_ok(self.sv@, self.lo as int, self.hi as int, self.cands@[self.t as int].lms@)
    }

    open spec fn post(&self, out: EntOut) -> bool {
        ent_out_ok(self.sv@, self.maps@, self.pm, self.lo as int, self.hi as int, out)
    }

    fn declared_rows(&self) -> (u64, u64) { (self.lo as u64, self.hi as u64) }

    fn run(self) -> (out: EntOut) {
        let EntTask { c, maps, cands, t, lo, hi, pm, sv } = self;
        let ms: &Vec<PMap> = &*maps;
        let lmv: &Vec<u64> = &cands[t].lms;
        let np = (pm + 1) as usize;
        let mut es: Vec<Vec<Ent>> = Vec::new();
        let ghost mut rs: Seq<Seq<int>> = Seq::empty();
        let mut p: usize = 0;
        while p < np
            invariant
                p <= np, np == pm + 1, es@.len() == p, rs.len() == p,
                forall|q: int| 0 <= q < p ==> (#[trigger] es@[q])@.len() == 0 && rs[q].len() == 0,
            decreases np - p,
        {
            es.push(Vec::new());
            proof { rs = rs.push(Seq::empty()); }
            p = p + 1;
        }
        // windows of 64 rows: the rows whose key passes its partition's filter as one mask (only `l_orderkey` is read
        // for every row), then per passing row its entry
        let tab = low_bit_table();
        let mut p: usize = lo;
        let mut wi: usize = 0;
        while p < hi
            invariant
                cols_ok(c, sv@), maps_ok(ms@, pm), lo <= p <= hi, hi <= c.nl, np == pm + 1, tab@.len() == 64,
                es@.len() == np, rs.len() == np,
                lm_ok(sv@, lo as int, hi as int, lmv@), p < hi ==> p == lo + 64 * wi,
                forall|q: int| 0 <= q <= pm ==> ents_ok(sv@, ms@[q].km, pm, q, lo as int, p as int, (#[trigger] es@[q])@, rs[q]),
            decreases hi - p,
        {
            let w: usize = if hi - p < 64 { hi - p } else { 64 };
            let fm = filter_mask(&c, ms, pm, p, w, sv);
            let lw = lmv[wi];
            let mut fr: u64 = fm;
            let ghost mut pos: int = 0;
            while fr != 0
                invariant
                    cols_ok(c, sv@), maps_ok(ms@, pm), lo <= p, p + w <= hi, hi <= c.nl, 1 <= w <= 64, np == pm + 1, tab@.len() == 64,
                    es@.len() == np, rs.len() == np,
                    lm_ok(sv@, lo as int, hi as int, lmv@), p == lo + 64 * wi, wi < lmv@.len(), lw == lmv@[wi as int],
                    forall|u: u64| u < 64 ==> #[trigger] bit(fm, u) == (u < w && fpass(ms@, pm, lk(sv@)[p + u] as u64)),
                    0 <= pos <= w,
                    forall|u: u64| u < 64 ==> #[trigger] bit(fr, u) == (bit(fm, u) && u >= pos),
                    forall|q: int| 0 <= q <= pm ==> ents_ok(sv@, ms@[q].km, pm, q, lo as int, p + pos, (#[trigger] es@[q])@, rs[q]),
                decreases 64 - pos,
            {
                let u = low_bit(fr, &tab);
                let j = p + u as usize;
                proof {
                    assert(bit(fm, u));
                    assert forall|x: u64| pos <= x < u implies !#[trigger] bit(fm, x) by { assert(!bit(fr, x)); }
                    lemma_ents_gap(sv@, ms@, pm, lo as int, p as int, pos, u as int, w as int, fm, es@, rs);
                }
                let kk = c.lk[j];
                let q = part(pm, kk as u64);
                let lt = (lw >> u) & 1u64 == 1u64;
                proof {
                    assert(bit(lmv@[wi as int], u) == late(sv@, lo + 64 * wi + u));
                    assert(lt == late(sv@, j as int));
                }
                let ent = Ent { key: kk, sup: c.ls[j], late: lt };
                let ghost (es0, rs0) = (es@, rs);
                es[q].push(ent);
                proof {
                    rs = rs.update(q as int, rs[q as int].push(j as int));
                    lemma_ents_push(sv@, ms@, pm, lo as int, j as int, es0, rs0, es@, rs, q as int);
                }
                let ghost fr0 = fr;
                fr = fr & !(1u64 << u);
                proof {
                    assert forall|x: u64| x < 64 implies #[trigger] bit(fr, x) == (bit(fm, x) && x >= u + 1) by {
                        lemma_clear_bit(fr0, u, x);
                        if x >= pos && x < u { assert(!bit(fr0, x)); }
                    }
                    pos = u + 1;
                }
            }
            proof {
                assert forall|x: u64| pos <= x < w implies !#[trigger] bit(fm, x) by {
                    lemma_bit_zero(x);
                    assert(!bit(fr, x));
                }
                lemma_ents_gap(sv@, ms@, pm, lo as int, p as int, pos, w as int, w as int, fm, es@, rs);
            }
            p = p + w;
            wi = wi + 1;
        }
        EntOut { es, rs: Ghost(rs) }
    }
}

/// Key `k` passes the filter of its partition.
pub open spec fn fpass(ms: Seq<PMap>, pm: u64, k: u64) -> bool {
    fhas(ms[part_of(pm, k)].kf, k)
}

/// The rows of the window `[p, p + w)` whose key passes its partition's filter, as a mask (bit `u`: row `p + u`).
#[inline(always)]
fn filter_mask(c: &Cols, ms: &Vec<PMap>, pm: u64, p: usize, w: usize, Ghost(sv): Ghost<StoresView>) -> (fm: u64)
    requires cols_ok(*c, sv), maps_ok(ms@, pm), 1 <= w <= 64, p + w <= c.nl,
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(fm, u) == (u < w && fpass(ms@, pm, lk(sv)[p + u] as u64)),
    no_unwind
{
    let (_, lk1) = c.lk.split_at(p);
    let (lkw, _) = lk1.split_at(w);
    proof { assert(lkw@ =~= lk(sv).subrange(p as int, p + w)); }
    let mut fm: u64 = 0;
    let mut t: usize = 0;
    proof { assert forall|u: u64| u < 64 implies !#[trigger] bit(fm, u) by { lemma_bit_zero(u); } }
    while t < w
        invariant
            maps_ok(ms@, pm), 1 <= w <= 64, lkw@.len() == w, lkw@ == lk(sv).subrange(p as int, p + w), t <= w,
            forall|u: u64| u < 64 ==> #[trigger] bit(fm, u) == (u < t && fpass(ms@, pm, lkw@[u as int] as u64)),
        decreases w - t,
    {
        let k = lkw[t] as u64;
        let q = part(pm, k);
        proof { assert(pmap_ok(ms@[q as int])); }
        let f: &KeyFilter = &ms[q].kf;
        let b: u64 = if filter_test(f, k) { 1 } else { 0 };
        let ghost fm0 = fm;
        fm = fm | (b << (t as u64));
        proof {
            assert forall|u: u64| u < 64 implies #[trigger] bit(fm, u) == (u < t + 1 && fpass(ms@, pm, lkw@[u as int] as u64)) by {
                lemma_bit_or(fm0, b, t as u64, u);
            }
        }
        t = t + 1;
    }
    proof {
        assert forall|u: u64| u < 64 implies #[trigger] bit(fm, u) == (u < w && fpass(ms@, pm, lk(sv)[p + u] as u64)) by {
            if u < w { assert(lkw@[u as int] == lk(sv)[p + u]); }
        }
    }
    fm
}

/// The rows from `p + pos` up to `p + y`, whose mask bits are clear, have no key in their partition's set: the
/// entries also cover them.
proof fn lemma_ents_gap(sv: StoresView, ms: Seq<PMap>, pm: u64, lo: int, p: int, pos: int, y: int, w: int, fm: u64,
    es: Seq<Vec<Ent>>, rs: Seq<Seq<int>>)
    requires
        maps_ok(ms, pm), 0 <= lo <= p, 0 <= pos <= y <= w <= 64, p + w <= n_l(sv), es.len() == pm + 1, rs.len() == pm + 1,
        forall|u: u64| u < 64 ==> #[trigger] bit(fm, u) == (u < w && fpass(ms, pm, lk(sv)[p + u] as u64)),
        forall|u: u64| pos <= u < y ==> !#[trigger] bit(fm, u),
        forall|q: int| 0 <= q <= pm ==> ents_ok(sv, ms[q].km, pm, q, lo, p + pos, (#[trigger] es[q])@, rs[q]),
    ensures forall|q: int| 0 <= q <= pm ==> ents_ok(sv, ms[q].km, pm, q, lo, p + y, (#[trigger] es[q])@, rs[q]),
{
    assert forall|q: int| 0 <= q <= pm implies ents_ok(sv, ms[q].km, pm, q, lo, p + y, (#[trigger] es[q])@, rs[q]) by {
        assert(ents_ok(sv, ms[q].km, pm, q, lo, p + pos, es[q]@, rs[q]));
        assert forall|i: int| lo <= i < p + y && part_of(pm, lk(sv)[i] as u64) == q && km_has(ms[q].km, lk(sv)[i] as u64)
            implies exists|e: int| 0 <= e < rs[q].len() && #[trigger] rs[q][e] == i by {
            if i >= p + pos {
                let u = (i - p) as u64;
                assert(!bit(fm, u));
                assert(pmap_ok(ms[q]));
                lemma_filter_sound(ms[q].kf, ms[q].km, lk(sv)[i] as u64);
                assert(fpass(ms, pm, lk(sv)[p + u] as u64));
            }
        }
    }
}

/// Row `j` joins the entries `es0` (rows `rs0`) of its partition `p`.
proof fn lemma_ents_push1(sv: StoresView, km: KeyMap, pm: u64, p: int, lo: int, j: int, es0: Seq<Ent>, rs0: Seq<int>,
    es: Seq<Ent>, rs: Seq<int>)
    requires
        ents_ok(sv, km, pm, p, lo, j, es0, rs0), 0 <= lo <= j < n_l(sv), p == part_of(pm, lk(sv)[j] as u64),
        es == es0.push(Ent { key: lk(sv)[j], sup: ls(sv)[j], late: late(sv, j) }), rs == rs0.push(j),
    ensures ents_ok(sv, km, pm, p, lo, j + 1, es, rs),
{
    let n0 = rs0.len() as int;
    assert forall|e: int| 0 <= e < es.len() implies lo <= #[trigger] rs[e] < j + 1 by {
        if e < n0 { assert(rs[e] == rs0[e]); }
    }
    assert forall|e: int| 0 <= e < es.len() implies ent_row(sv, pm, p, #[trigger] es[e], rs[e]) by {
        if e < n0 { assert(rs[e] == rs0[e] && es[e] == es0[e]); }
    }
    assert forall|i: int| lo <= i < j + 1 && part_of(pm, lk(sv)[i] as u64) == p && km_has(km, lk(sv)[i] as u64)
        implies exists|e: int| 0 <= e < rs.len() && #[trigger] rs[e] == i by {
        if i == j {
            assert(rs[n0] == j);
        } else {
            let e = choose|e: int| 0 <= e < rs0.len() && #[trigger] rs0[e] == i;
            assert(rs[e] == i);
        }
    }
}

/// Row `j` of another partition than `q`: the entries of `q` stay and cover it.
proof fn lemma_ents_other(sv: StoresView, km: KeyMap, pm: u64, q: int, lo: int, j: int, es: Seq<Ent>, rs: Seq<int>)
    requires ents_ok(sv, km, pm, q, lo, j, es, rs), 0 <= lo <= j < n_l(sv), q != part_of(pm, lk(sv)[j] as u64),
    ensures ents_ok(sv, km, pm, q, lo, j + 1, es, rs),
{
    assert forall|i: int| lo <= i < j + 1 && part_of(pm, lk(sv)[i] as u64) == q && km_has(km, lk(sv)[i] as u64)
        implies exists|e: int| 0 <= e < rs.len() && #[trigger] rs[e] == i by {
        if i == j { assert(false); }
    }
}

/// Row `j` joins the entries of its partition `p`.
proof fn lemma_ents_push(sv: StoresView, ms: Seq<PMap>, pm: u64, lo: int, j: int, es0: Seq<Vec<Ent>>, rs0: Seq<Seq<int>>,
    es: Seq<Vec<Ent>>, rs: Seq<Seq<int>>, p: int)
    requires
        maps_ok(ms, pm), 0 <= lo <= j < n_l(sv), 0 <= p <= pm, p == part_of(pm, lk(sv)[j] as u64),
        es0.len() == pm + 1, rs0.len() == pm + 1,
        forall|q: int| 0 <= q <= pm ==> ents_ok(sv, ms[q].km, pm, q, lo, j, (#[trigger] es0[q])@, rs0[q]),
        es.len() == pm + 1, rs == rs0.update(p, rs0[p].push(j)),
        forall|q: int| 0 <= q <= pm && q != p ==> #[trigger] es[q] == es0[q],
        es[p]@ == es0[p]@.push(Ent { key: lk(sv)[j], sup: ls(sv)[j], late: late(sv, j) }),
    ensures forall|q: int| 0 <= q <= pm ==> ents_ok(sv, ms[q].km, pm, q, lo, j + 1, (#[trigger] es[q])@, rs[q]),
{
    assert forall|q: int| 0 <= q <= pm implies ents_ok(sv, ms[q].km, pm, q, lo, j + 1, (#[trigger] es[q])@, rs[q]) by {
        assert(ents_ok(sv, ms[q].km, pm, q, lo, j, es0[q]@, rs0[q]));
        if q != p {
            assert(es[q] == es0[q] && rs[q] == rs0[q]);
            lemma_ents_other(sv, ms[q].km, pm, q, lo, j, es0[q]@, rs0[q]);
        } else {
            lemma_ents_push1(sv, ms[q].km, pm, q, lo, j, es0[q]@, rs0[q], es[q]@, rs[q]);
        }
    }
}

/// Row `j`, whose key is in no set of its partition, adds no entry.
proof fn lemma_ents_skip(sv: StoresView, ms: Seq<PMap>, pm: u64, lo: int, j: int, es: Seq<Vec<Ent>>, rs: Seq<Seq<int>>)
    requires
        maps_ok(ms, pm), 0 <= lo <= j < n_l(sv), es.len() == pm + 1, rs.len() == pm + 1,
        !km_has(ms[part_of(pm, lk(sv)[j] as u64)].km, lk(sv)[j] as u64),
        forall|q: int| 0 <= q <= pm ==> ents_ok(sv, ms[q].km, pm, q, lo, j, (#[trigger] es[q])@, rs[q]),
    ensures forall|q: int| 0 <= q <= pm ==> ents_ok(sv, ms[q].km, pm, q, lo, j + 1, (#[trigger] es[q])@, rs[q]),
{
    assert forall|q: int| 0 <= q <= pm implies ents_ok(sv, ms[q].km, pm, q, lo, j + 1, (#[trigger] es[q])@, rs[q]) by {
        assert(ents_ok(sv, ms[q].km, pm, q, lo, j, es[q]@, rs[q]));
        assert forall|i: int| lo <= i < j + 1 && part_of(pm, lk(sv)[i] as u64) == q && km_has(ms[q].km, lk(sv)[i] as u64)
            implies exists|e: int| 0 <= e < rs[q].len() && #[trigger] rs[q][e] == i by {
            if i == j { assert(false); }
        }
    }
}

pub struct OrdTask {
    pub c: Cols,
    pub maps: Arc<Vec<PMap>>,
    pub lo: usize,
    pub hi: usize,
    pub pm: u64,
    pub sv: Ghost<StoresView>,
}

pub struct OrdOut {
    pub es: Vec<Vec<i64>>,
    pub rs: Ghost<Seq<Seq<int>>>,
}

pub open spec fn ord_out_ok(sv: StoresView, maps: Seq<PMap>, pm: u64, lo: int, hi: int, out: OrdOut) -> bool {
    &&& out.es@.len() == pm + 1
    &&& out.rs@.len() == pm + 1
    &&& forall|p: int| 0 <= p <= pm ==> ords_ok(sv, maps[p].km, pm, p, lo, hi, (#[trigger] out.es@[p])@, out.rs@[p])
}

impl WorkerTask for OrdTask {
    type Output = OrdOut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& maps_ok(self.maps@, self.pm)
        &&& self.lo <= self.hi <= self.c.no
    }

    open spec fn post(&self, out: OrdOut) -> bool {
        ord_out_ok(self.sv@, self.maps@, self.pm, self.lo as int, self.hi as int, out)
    }

    fn declared_rows(&self) -> (u64, u64) { (self.lo as u64, self.hi as u64) }

    fn run(self) -> (out: OrdOut) {
        let OrdTask { c, maps, lo, hi, pm, sv } = self;
        let ms: &Vec<PMap> = &*maps;
        let np = (pm + 1) as usize;
        let mut es: Vec<Vec<i64>> = Vec::new();
        let ghost mut rs: Seq<Seq<int>> = Seq::empty();
        let mut p: usize = 0;
        while p < np
            invariant
                p <= np, np == pm + 1, es@.len() == p, rs.len() == p,
                forall|q: int| 0 <= q < p ==> (#[trigger] es@[q])@.len() == 0 && rs[q].len() == 0,
            decreases np - p,
        {
            es.push(Vec::new());
            proof { rs = rs.push(Seq::empty()); }
            p = p + 1;
        }
        let mut o: usize = lo;
        while o < hi
            invariant
                cols_ok(c, sv@), maps_ok(ms@, pm), lo <= o <= hi, hi <= c.no, np == pm + 1,
                es@.len() == np, rs.len() == np,
                forall|q: int| 0 <= q <= pm ==> ords_ok(sv@, ms@[q].km, pm, q, lo as int, o as int, (#[trigger] es@[q])@, rs[q]),
            decreases hi - o,
        {
            let ghost (es0, rs0) = (es@, rs);
            let mut added = false;
            let kk = c.ok[o];
            let k = kk as u64;
            let p = part(pm, k);
            proof { assert(pmap_ok(ms@[p as int])); }
            // the filter first (rarely passes), then the status (a coin flip)
            if may_have(&ms[p].kf, k, Ghost(ms@[p as int].km)) && status_f(&c, o, sv) {
                {
                    es[p].push(kk);
                    proof {
                        rs = rs.update(p as int, rs[p as int].push(o as int));
                        lemma_ords_push(sv@, ms@, pm, lo as int, o as int, es0, rs0, es@, rs, p as int);
                    }
                    added = true;
                }
            }
            if !added {
                proof { lemma_ords_skip(sv@, ms@, pm, lo as int, o as int, es@, rs); }
            }
            o = o + 1;
        }
        OrdOut { es, rs: Ghost(rs) }
    }
}

/// Orders row `o` joins the entries of its partition `p`.
proof fn lemma_ords_push(sv: StoresView, ms: Seq<PMap>, pm: u64, lo: int, o: int, es0: Seq<Vec<i64>>, rs0: Seq<Seq<int>>,
    es: Seq<Vec<i64>>, rs: Seq<Seq<int>>, p: int)
    requires
        maps_ok(ms, pm), 0 <= lo <= o < n_o(sv), 0 <= p <= pm, fstat(sv, o), p == part_of(pm, ok(sv)[o] as u64),
        es0.len() == pm + 1, rs0.len() == pm + 1,
        forall|q: int| 0 <= q <= pm ==> ords_ok(sv, ms[q].km, pm, q, lo, o, (#[trigger] es0[q])@, rs0[q]),
        es.len() == pm + 1, rs == rs0.update(p, rs0[p].push(o)),
        forall|q: int| 0 <= q <= pm && q != p ==> #[trigger] es[q] == es0[q],
        es[p]@ == es0[p]@.push(ok(sv)[o]),
    ensures forall|q: int| 0 <= q <= pm ==> ords_ok(sv, ms[q].km, pm, q, lo, o + 1, (#[trigger] es[q])@, rs[q]),
{
    assert forall|q: int| 0 <= q <= pm implies ords_ok(sv, ms[q].km, pm, q, lo, o + 1, (#[trigger] es[q])@, rs[q]) by {
        assert(ords_ok(sv, ms[q].km, pm, q, lo, o, es0[q]@, rs0[q]));
        if q != p {
            assert(es[q] == es0[q] && rs[q] == rs0[q]);
            assert forall|i: int| lo <= i < o + 1 && fstat(sv, i) && part_of(pm, ok(sv)[i] as u64) == q
                && km_has(ms[q].km, ok(sv)[i] as u64) implies exists|e: int| 0 <= e < rs[q].len() && #[trigger] rs[q][e] == i by {
                if i == o { assert(false); }
            }
        } else {
            let n0 = rs0[p].len();
            assert forall|e: int| 0 <= e < es[q]@.len() implies lo <= #[trigger] rs[q][e] < o + 1 by {
                if e < n0 { assert(rs[q][e] == rs0[p][e]); }
            }
            assert forall|e: int| 0 <= e < es[q]@.len() implies #[trigger] es[q]@[e] == ok(sv)[rs[q][e]] && fstat(sv, rs[q][e]) by {
                if e < n0 { assert(rs[q][e] == rs0[p][e] && es[q]@[e] == es0[p]@[e]); }
            }
            assert forall|i: int| lo <= i < o + 1 && fstat(sv, i) && part_of(pm, ok(sv)[i] as u64) == q
                && km_has(ms[q].km, ok(sv)[i] as u64) implies exists|e: int| 0 <= e < rs[q].len() && #[trigger] rs[q][e] == i by {
                if i == o {
                    assert(rs[q][n0 as int] == o);
                } else {
                    let e = choose|e: int| 0 <= e < rs0[p].len() && #[trigger] rs0[p][e] == i;
                    assert(rs[q][e] == i);
                }
            }
        }
    }
}

/// Orders row `o`, not `F` or with its key in no set of its partition, adds no entry.
proof fn lemma_ords_skip(sv: StoresView, ms: Seq<PMap>, pm: u64, lo: int, o: int, es: Seq<Vec<i64>>, rs: Seq<Seq<int>>)
    requires
        maps_ok(ms, pm), 0 <= lo <= o < n_o(sv), es.len() == pm + 1, rs.len() == pm + 1,
        fstat(sv, o) ==> !km_has(ms[part_of(pm, ok(sv)[o] as u64)].km, ok(sv)[o] as u64),
        forall|q: int| 0 <= q <= pm ==> ords_ok(sv, ms[q].km, pm, q, lo, o, (#[trigger] es[q])@, rs[q]),
    ensures forall|q: int| 0 <= q <= pm ==> ords_ok(sv, ms[q].km, pm, q, lo, o + 1, (#[trigger] es[q])@, rs[q]),
{
    assert forall|q: int| 0 <= q <= pm implies ords_ok(sv, ms[q].km, pm, q, lo, o + 1, (#[trigger] es[q])@, rs[q]) by {
        assert(ords_ok(sv, ms[q].km, pm, q, lo, o, es[q]@, rs[q]));
        assert forall|i: int| lo <= i < o + 1 && fstat(sv, i) && part_of(pm, ok(sv)[i] as u64) == q
            && km_has(ms[q].km, ok(sv)[i] as u64) implies exists|e: int| 0 <= e < rs[q].len() && #[trigger] rs[q][e] == i by {
            if i == o { assert(false); }
        }
    }
}

// ------------------------------------------------------------------------------------------------ 4. per-slot state

/// The state of one partition's slots (see the module header).
pub struct PState {
    pub seen: Vec<bool>,
    pub s0: Vec<i64>,
    pub multi: Vec<bool>,
    pub hasl: Vec<bool>,
    pub l0: Vec<i64>,
    pub lmulti: Vec<bool>,
    pub fl: Vec<bool>,
}

pub open spec fn pst_len(st: PState, n: int) -> bool {
    &&& st.seen@.len() == n && st.s0@.len() == n && st.multi@.len() == n
    &&& st.hasl@.len() == n && st.l0@.len() == n && st.lmulti@.len() == n && st.fl@.len() == n
}

/// Slot `s` of key set `km` has the state of its key over the done lineitem rows `dl` and done orders rows `dor`.
pub open spec fn slot_ok(sv: StoresView, km: KeyMap, st: PState, s: int, dl: spec_fn(int) -> bool, dor: spec_fn(int) -> bool) -> bool {
    let kk = km.keys@[s] as i64;
    &&& facts(sv, dl, kk, false, st.seen@[s], st.s0@[s], st.multi@[s])
    &&& facts(sv, dl, kk, true, st.hasl@[s], st.l0@[s], st.lmulti@[s])
    &&& st.fl@[s] == fdone(sv, dor, kk)
}

/// Every slot of partition `p` whose key belongs to `p` has its state.
pub open spec fn pst_ok(sv: StoresView, km: KeyMap, pm: u64, p: int, st: PState, dl: spec_fn(int) -> bool, dor: spec_fn(int) -> bool) -> bool {
    &&& pst_len(st, km.nslots as int)
    &&& forall|s: int| 0 <= s < km.nslots && occ(km, s) && part_of(pm, km.keys@[s]) == p ==> #[trigger] slot_ok(sv, km, st, s, dl, dor)
}

/// A slot key read as an order key, and back.
pub proof fn lemma_key_back(x: u64, kk: i64)
    ensures (x as i64 == kk) == (x == kk as u64),
{
    assert((x as i64 == kk) == (x == kk as u64)) by (bit_vector);
}

/// The state of slot `s` after one more row of its key with supplier `sup` and lateness `lt`.
#[inline(always)]
fn fold_row(st: &mut PState, s: usize, sup: i64, lt: bool)
    requires pst_len(*old(st), old(st).seen@.len() as int), s < old(st).seen@.len(),
    ensures
        pst_len(*final(st), old(st).seen@.len() as int),
        final(st).seen@ == old(st).seen@.update(s as int, true),
        final(st).s0@ == old(st).s0@.update(s as int, if old(st).seen@[s as int] { old(st).s0@[s as int] } else { sup }),
        final(st).multi@ == old(st).multi@.update(s as int,
            old(st).multi@[s as int] || (old(st).seen@[s as int] && sup != old(st).s0@[s as int])),
        final(st).hasl@ == if lt { old(st).hasl@.update(s as int, true) } else { old(st).hasl@ },
        final(st).l0@ == if lt { old(st).l0@.update(s as int, if old(st).hasl@[s as int] { old(st).l0@[s as int] } else { sup }) }
            else { old(st).l0@ },
        final(st).lmulti@ == if lt { old(st).lmulti@.update(s as int,
            old(st).lmulti@[s as int] || (old(st).hasl@[s as int] && sup != old(st).l0@[s as int])) } else { old(st).lmulti@ },
        final(st).fl@ == old(st).fl@,
    no_unwind
{
    if !st.seen[s] {
        st.seen[s] = true;
        st.s0[s] = sup;
    } else if sup != st.s0[s] {
        st.multi[s] = true;
    }
    if lt {
        if !st.hasl[s] {
            st.hasl[s] = true;
            st.l0[s] = sup;
        } else if sup != st.l0[s] {
            st.lmulti[s] = true;
        }
    }
}

/// One more done lineitem row `r`: slot `s` (holding `r`'s key) takes the step, every other slot keeps its state.
proof fn lemma_fold_row(sv: StoresView, km: KeyMap, pm: u64, p: int, st: PState, st2: PState, hit: Option<int>, r: int,
    d1: spec_fn(int) -> bool, d2: spec_fn(int) -> bool, dor: spec_fn(int) -> bool)
    requires
        km_ok(km), pst_ok(sv, km, pm, p, st, d1, dor), 0 <= r < n_l(sv),
        forall|j: int| #[trigger] d2(j) == (d1(j) || j == r),
        hit matches Some(s) ==> 0 <= s < km.nslots && occ(km, s) && km.keys@[s] == lk(sv)[r] as u64,
        hit is None ==> !km_has(km, lk(sv)[r] as u64) && st2 == st,
        hit matches Some(s) ==> ({
            &&& pst_len(st2, km.nslots as int)
            &&& st2.seen@ == st.seen@.update(s, true)
            &&& st2.s0@ == st.s0@.update(s, if st.seen@[s] { st.s0@[s] } else { ls(sv)[r] })
            &&& st2.multi@ == st.multi@.update(s, st.multi@[s] || (st.seen@[s] && ls(sv)[r] != st.s0@[s]))
            &&& st2.hasl@ == if late(sv, r) { st.hasl@.update(s, true) } else { st.hasl@ }
            &&& st2.l0@ == if late(sv, r) { st.l0@.update(s, if st.hasl@[s] { st.l0@[s] } else { ls(sv)[r] }) } else { st.l0@ }
            &&& st2.lmulti@ == if late(sv, r) { st.lmulti@.update(s, st.lmulti@[s] || (st.hasl@[s] && ls(sv)[r] != st.l0@[s])) }
                    else { st.lmulti@ }
            &&& st2.fl@ == st.fl@
        }),
    ensures pst_ok(sv, km, pm, p, st2, d2, dor),
{
    assert forall|s: int| 0 <= s < km.nslots && occ(km, s) && part_of(pm, km.keys@[s]) == p
        implies #[trigger] slot_ok(sv, km, st2, s, d2, dor) by {
        assert(slot_ok(sv, km, st, s, d1, dor));
        let kk = km.keys@[s] as i64;
        lemma_key_back(km.keys@[s], lk(sv)[r]);
        lemma_facts_step(sv, d1, d2, kk, false, st.seen@[s], st.s0@[s], st.multi@[s], r);
        lemma_facts_step(sv, d1, d2, kk, true, st.hasl@[s], st.l0@[s], st.lmulti@[s], r);
        match hit {
            Some(h) => {
                if s != h && lk(sv)[r] == kk {
                    lemma_km_unique(km, s, h);
                }
            },
            None => {
                if lk(sv)[r] == kk { assert(km_has(km, lk(sv)[r] as u64)); }
            },
        }
    }
}

/// One more done orders row `r` (an `F` order): slot `s` (holding its key) is marked, every other slot keeps its flag.
proof fn lemma_fold_ord(sv: StoresView, km: KeyMap, pm: u64, p: int, st: PState, st2: PState, hit: Option<int>, r: int,
    dl: spec_fn(int) -> bool, d1: spec_fn(int) -> bool, d2: spec_fn(int) -> bool)
    requires
        km_ok(km), pst_ok(sv, km, pm, p, st, dl, d1), 0 <= r < n_o(sv), fstat(sv, r),
        forall|j: int| #[trigger] d2(j) == (d1(j) || j == r),
        hit matches Some(s) ==> 0 <= s < km.nslots && occ(km, s) && km.keys@[s] == ok(sv)[r] as u64
            && st2 == (PState { fl: st2.fl, ..st }) && st2.fl@ == st.fl@.update(s, true),
        hit is None ==> !km_has(km, ok(sv)[r] as u64) && st2 == st,
    ensures pst_ok(sv, km, pm, p, st2, dl, d2),
{
    assert forall|s: int| 0 <= s < km.nslots && occ(km, s) && part_of(pm, km.keys@[s]) == p
        implies #[trigger] slot_ok(sv, km, st2, s, dl, d2) by {
        assert(slot_ok(sv, km, st, s, dl, d1));
        let kk = km.keys@[s] as i64;
        lemma_key_back(km.keys@[s], ok(sv)[r]);
        lemma_fdone_step(sv, d1, d2, kk, r);
        match hit {
            Some(h) => {
                if s != h && ok(sv)[r] == kk {
                    lemma_km_unique(km, s, h);
                }
            },
            None => {
                if ok(sv)[r] == kk { assert(km_has(km, ok(sv)[r] as u64)); }
            },
        }
    }
}

/// The lineitem entries of one range `[b, b2)` all folded: the done rows become every row before `b2`.
proof fn lemma_fold_next(sv: StoresView, km: KeyMap, pm: u64, p: int, st: PState, b: int, b2: int, es: Seq<Ent>, rs: Seq<int>,
    dor: spec_fn(int) -> bool)
    requires
        km_ok(km), b <= b2, pst_ok(sv, km, pm, p, st, done_upto(b, rs, rs.len() as int), dor),
        ents_ok(sv, km, pm, p, b, b2, es, rs),
    ensures pst_ok(sv, km, pm, p, st, done_upto(b2, Seq::<int>::empty(), 0), dor),
{
    let d1 = done_upto(b, rs, rs.len() as int);
    let d2 = done_upto(b2, Seq::<int>::empty(), 0);
    assert forall|s: int| 0 <= s < km.nslots && occ(km, s) && part_of(pm, km.keys@[s]) == p
        implies #[trigger] slot_ok(sv, km, st, s, d2, dor) by {
        assert(slot_ok(sv, km, st, s, d1, dor));
        let kk = km.keys@[s] as i64;
        assert forall|j: int| 0 <= j < n_l(sv) && lk(sv)[j] == kk implies d1(j) == d2(j) by {
            lemma_key_back(km.keys@[s], lk(sv)[j]);
            if d1(j) && j >= b {
                let x = choose|x: int| 0 <= x < rs.len() && rs[x] == j;
                assert(b <= rs[x] < b2);
            }
            if d2(j) && j >= b {
                assert(km_has(km, lk(sv)[j] as u64));
                let x = choose|x: int| 0 <= x < rs.len() && #[trigger] rs[x] == j;
            }
        }
        lemma_facts_ext(sv, d1, d2, kk, false, st.seen@[s], st.s0@[s], st.multi@[s]);
        lemma_facts_ext(sv, d1, d2, kk, true, st.hasl@[s], st.l0@[s], st.lmulti@[s]);
    }
}

/// The orders entries of one range `[b, b2)` all folded: the done orders rows become every row before `b2`.
proof fn lemma_fold_onext(sv: StoresView, km: KeyMap, pm: u64, p: int, st: PState, b: int, b2: int, es: Seq<i64>, rs: Seq<int>,
    dl: spec_fn(int) -> bool)
    requires
        km_ok(km), b <= b2, pst_ok(sv, km, pm, p, st, dl, done_upto(b, rs, rs.len() as int)),
        ords_ok(sv, km, pm, p, b, b2, es, rs),
    ensures pst_ok(sv, km, pm, p, st, dl, done_upto(b2, Seq::<int>::empty(), 0)),
{
    let d1 = done_upto(b, rs, rs.len() as int);
    let d2 = done_upto(b2, Seq::<int>::empty(), 0);
    assert forall|s: int| 0 <= s < km.nslots && occ(km, s) && part_of(pm, km.keys@[s]) == p
        implies #[trigger] slot_ok(sv, km, st, s, dl, d2) by {
        assert(slot_ok(sv, km, st, s, dl, d1));
        let kk = km.keys@[s] as i64;
        assert forall|o: int| 0 <= o < n_o(sv) && ok(sv)[o] == kk && fstat(sv, o) implies d1(o) == d2(o) by {
            lemma_key_back(km.keys@[s], ok(sv)[o]);
            if d1(o) && o >= b {
                let x = choose|x: int| 0 <= x < rs.len() && rs[x] == o;
                assert(b <= rs[x] < b2);
            }
            if d2(o) && o >= b {
                assert(km_has(km, ok(sv)[o] as u64));
                let x = choose|x: int| 0 <= x < rs.len() && #[trigger] rs[x] == o;
            }
        }
        lemma_fdone_ext_f(sv, d1, d2, kk);
    }
}

/// `fdone` depends only on the done `F` orders rows of key `kk`.
pub proof fn lemma_fdone_ext_f(sv: StoresView, d1: spec_fn(int) -> bool, d2: spec_fn(int) -> bool, kk: i64)
    requires forall|o: int| 0 <= o < n_o(sv) && ok(sv)[o] == kk && fstat(sv, o) ==> d1(o) == d2(o),
    ensures fdone(sv, d1, kk) == fdone(sv, d2, kk),
{
    if fdone(sv, d1, kk) {
        let o = choose|o: int| 0 <= o < n_o(sv) && d1(o) && #[trigger] ok(sv)[o] == kk && fstat(sv, o);
        assert(d2(o));
    }
    if fdone(sv, d2, kk) {
        let o = choose|o: int| 0 <= o < n_o(sv) && d2(o) && #[trigger] ok(sv)[o] == kk && fstat(sv, o);
        assert(d1(o));
    }
}

/// The empty state: nothing done.
proof fn lemma_pst_empty(sv: StoresView, km: KeyMap, pm: u64, p: int, st: PState)
    requires
        pst_len(st, km.nslots as int),
        forall|s: int| 0 <= s < km.nslots ==> !(#[trigger] st.seen@[s]) && !st.hasl@[s] && !st.multi@[s] && !st.lmulti@[s] && !st.fl@[s],
    ensures pst_ok(sv, km, pm, p, st, done_upto(0, Seq::<int>::empty(), 0), done_upto(0, Seq::<int>::empty(), 0)),
{
    let d = done_upto(0, Seq::<int>::empty(), 0);
    assert forall|s: int| 0 <= s < km.nslots && occ(km, s) && part_of(pm, km.keys@[s]) == p
        implies #[trigger] slot_ok(sv, km, st, s, d, d) by {
        let kk = km.keys@[s] as i64;
        assert(!st.seen@[s]);
        lemma_facts_empty(sv, d, kk, false, st.s0@[s]);
        lemma_facts_empty(sv, d, kk, true, st.l0@[s]);
    }
}

pub struct FoldTask {
    pub maps: Arc<Vec<PMap>>,
    pub ents: Arc<Vec<EntOut>>,
    pub ords: Arc<Vec<OrdOut>>,
    pub lb: Arc<Vec<usize>>,
    pub ob: Arc<Vec<usize>>,
    pub p: usize,
    pub pm: u64,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for FoldTask {
    type Output = PState;

    open spec fn pre(&self) -> bool {
        let sv = self.sv@;
        &&& sv_facts(sv)
        &&& maps_ok(self.maps@, self.pm)
        &&& self.p <= self.pm
        &&& bnd_ok(self.lb@, self.ents@.len() as int, n_l(sv))
        &&& bnd_ok(self.ob@, self.ords@.len() as int, n_o(sv))
        &&& forall|t: int| 0 <= t < self.ents@.len() ==>
                ent_out_ok(sv, self.maps@, self.pm, self.lb@[t] as int, self.lb@[t + 1] as int, #[trigger] self.ents@[t])
        &&& forall|t: int| 0 <= t < self.ords@.len() ==>
                ord_out_ok(sv, self.maps@, self.pm, self.ob@[t] as int, self.ob@[t + 1] as int, #[trigger] self.ords@[t])
    }

    open spec fn post(&self, out: PState) -> bool {
        pst_ok(self.sv@, self.maps@[self.p as int].km, self.pm, self.p as int, out, all_rows(), all_rows())
    }

    fn declared_rows(&self) -> (u64, u64) { (self.p as u64, (self.p as u64).wrapping_add(1)) }

    fn run(self) -> (out: PState) {
        let FoldTask { maps, ents, ords, lb, ob, p, pm, sv } = self;
        let ghost sv = sv@;
        let ms: &Vec<PMap> = &*maps;
        proof { assert(pmap_ok(ms@[p as int])); }
        let km: &KeyMap = &ms[p].km;
        proof { lemma_km_sizes(*km); }
        let n = km.nslots;
        let mut st = PState {
            seen: vec![false; n], s0: zeros_i64(n), multi: vec![false; n],
            hasl: vec![false; n], l0: zeros_i64(n), lmulti: vec![false; n], fl: vec![false; n],
        };
        proof {
            assert forall|s: int| 0 <= s < n implies !(#[trigger] st.seen@[s]) && !st.hasl@[s] && !st.multi@[s]
                && !st.lmulti@[s] && !st.fl@[s] by {
                assert(vstd::pervasive::cloned(false, st.seen@[s]));
                assert(vstd::pervasive::cloned(false, st.hasl@[s]));
                assert(vstd::pervasive::cloned(false, st.multi@[s]));
                assert(vstd::pervasive::cloned(false, st.lmulti@[s]));
                assert(vstd::pervasive::cloned(false, st.fl@[s]));
            }
            lemma_pst_empty(sv, *km, pm, p as int, st);
        }
        let ghost dor0 = done_upto(0, Seq::<int>::empty(), 0);
        // the lineitem entries, task by task
        let es: &Vec<EntOut> = &*ents;
        let lbv: &Vec<usize> = &*lb;
        let nt = es.len();
        let mut t: usize = 0;
        while t < nt
            invariant
                sv_facts(sv), maps_ok(ms@, pm), p <= pm, *km == ms@[p as int].km, km_ok(*km), nt == es@.len(),
                bnd_ok(lbv@, nt as int, n_l(sv)),
                forall|u: int| 0 <= u < nt ==> ent_out_ok(sv, ms@, pm, lbv@[u] as int, lbv@[u + 1] as int, #[trigger] es@[u]),
                t <= nt,
                pst_ok(sv, *km, pm, p as int, st, done_upto(lbv@[t as int] as int, Seq::<int>::empty(), 0), dor0),
            decreases nt - t,
        {
            proof { assert(ent_out_ok(sv, ms@, pm, lbv@[t as int] as int, lbv@[t + 1] as int, es@[t as int])); }
            let v: &Vec<Ent> = &es[t].es[p];
            let ghost rs: Seq<int> = es@[t as int].rs@[p as int];
            let ghost b = lbv@[t as int] as int;
            proof {
                assert(ents_ok(sv, *km, pm, p as int, b, lbv@[t + 1] as int, v@, rs));
                assert(done_upto(b, Seq::<int>::empty(), 0) =~= done_upto(b, rs, 0));
            }
            let mut e: usize = 0;
            while e < v.len()
                invariant
                    sv_facts(sv), km_ok(*km), p <= pm, pm < 0x10000, 0 <= b, lbv@[t + 1] <= n_l(sv),
                    ents_ok(sv, *km, pm, p as int, b, lbv@[t + 1] as int, v@, rs),
                    e <= v@.len(),
                    pst_ok(sv, *km, pm, p as int, st, done_upto(b, rs, e as int), dor0),
                decreases v@.len() - e,
            {
                let x = v[e];
                let ghost st0 = st;
                let ghost r = rs[e as int];
                let hit = find(km, x.key as u64);
                match hit {
                    Some(s) => {
                        proof { lemma_km_sizes(*km); }
                        fold_row(&mut st, s, x.sup, x.late);
                    },
                    None => {},
                }
                proof {
                    let d1 = done_upto(b, rs, e as int);
                    let d2 = done_upto(b, rs, e + 1);
                    assert forall|j: int| #[trigger] d2(j) == (d1(j) || j == r) by {
                        if d2(j) && !(j < b) && j != r {
                            let y = choose|y: int| 0 <= y < e + 1 && rs[y] == j;
                            assert(y < e);
                        }
                    }
                    let gh: Option<int> = match hit { Some(s) => Some(s as int), None => None };
                    lemma_fold_row(sv, *km, pm, p as int, st0, st, gh, r, d1, d2, dor0);
                }
                e = e + 1;
            }
            proof {
                lemma_fold_next(sv, *km, pm, p as int, st, b, lbv@[t + 1] as int, v@, rs, dor0);
            }
            t = t + 1;
        }
        let ghost dl = all_rows();
        proof {
            let d = done_upto(n_l(sv), Seq::<int>::empty(), 0);
            assert forall|s: int| 0 <= s < km.nslots && occ(*km, s) && part_of(pm, km.keys@[s]) == p as int
                implies #[trigger] slot_ok(sv, *km, st, s, dl, dor0) by {
                assert(slot_ok(sv, *km, st, s, d, dor0));
                let kk = km.keys@[s] as i64;
                lemma_facts_ext(sv, d, dl, kk, false, st.seen@[s], st.s0@[s], st.multi@[s]);
                lemma_facts_ext(sv, d, dl, kk, true, st.hasl@[s], st.l0@[s], st.lmulti@[s]);
            }
        }
        // the `F` orders entries, task by task
        let os: &Vec<OrdOut> = &*ords;
        let obv: &Vec<usize> = &*ob;
        let no = os.len();
        let mut t: usize = 0;
        while t < no
            invariant
                sv_facts(sv), maps_ok(ms@, pm), p <= pm, *km == ms@[p as int].km, km_ok(*km), no == os@.len(),
                bnd_ok(obv@, no as int, n_o(sv)),
                forall|u: int| 0 <= u < no ==> ord_out_ok(sv, ms@, pm, obv@[u] as int, obv@[u + 1] as int, #[trigger] os@[u]),
                t <= no,
                pst_ok(sv, *km, pm, p as int, st, dl, done_upto(obv@[t as int] as int, Seq::<int>::empty(), 0)),
            decreases no - t,
        {
            proof { assert(ord_out_ok(sv, ms@, pm, obv@[t as int] as int, obv@[t + 1] as int, os@[t as int])); }
            let v: &Vec<i64> = &os[t].es[p];
            let ghost rs: Seq<int> = os@[t as int].rs@[p as int];
            let ghost b = obv@[t as int] as int;
            proof {
                assert(ords_ok(sv, *km, pm, p as int, b, obv@[t + 1] as int, v@, rs));
                assert(done_upto(b, Seq::<int>::empty(), 0) =~= done_upto(b, rs, 0));
            }
            let mut e: usize = 0;
            while e < v.len()
                invariant
                    sv_facts(sv), km_ok(*km), p <= pm, pm < 0x10000, 0 <= b, obv@[t + 1] <= n_o(sv),
                    ords_ok(sv, *km, pm, p as int, b, obv@[t + 1] as int, v@, rs),
                    e <= v@.len(),
                    pst_ok(sv, *km, pm, p as int, st, dl, done_upto(b, rs, e as int)),
                decreases v@.len() - e,
            {
                let ghost st0 = st;
                let ghost r = rs[e as int];
                let hit = find(km, v[e] as u64);
                match hit {
                    Some(s) => {
                        proof { lemma_km_sizes(*km); }
                        st.fl.set(s, true);
                    },
                    None => {},
                }
                proof {
                    let d1 = done_upto(b, rs, e as int);
                    let d2 = done_upto(b, rs, e + 1);
                    assert forall|j: int| #[trigger] d2(j) == (d1(j) || j == r) by {
                        if d2(j) && !(j < b) && j != r {
                            let y = choose|y: int| 0 <= y < e + 1 && rs[y] == j;
                            assert(y < e);
                        }
                    }
                    let gh: Option<int> = match hit { Some(s) => Some(s as int), None => None };
                    lemma_fold_ord(sv, *km, pm, p as int, st0, st, gh, r, dl, d1, d2);
                }
                e = e + 1;
            }
            proof {
                lemma_fold_onext(sv, *km, pm, p as int, st, b, obv@[t + 1] as int, v@, rs, dl);
            }
            t = t + 1;
        }
        proof {
            let d = done_upto(n_o(sv), Seq::<int>::empty(), 0);
            assert forall|s: int| 0 <= s < km.nslots && occ(*km, s) && part_of(pm, km.keys@[s]) == p as int
                implies #[trigger] slot_ok(sv, *km, st, s, dl, all_rows()) by {
                assert(slot_ok(sv, *km, st, s, dl, d));
                lemma_fdone_ext(sv, d, all_rows(), km.keys@[s] as i64);
            }
        }
        st
    }
}

// ------------------------------------------------------------------------------------------------ 5. counts

/// Whether an `F` order has key `k`, by a scan of every orders row (only for a row whose key is in no set).
pub fn order_f_slow(c: &Cols, k: i64, Ghost(sv): Ghost<StoresView>) -> (r: bool)
    requires cols_ok(*c, sv),
    ensures r == fdone(sv, all_rows(), k),
{
    let mut o: usize = 0;
    while o < c.no
        invariant cols_ok(*c, sv), o <= c.no,
            forall|q: int| 0 <= q < o ==> !(#[trigger] ok(sv)[q] == k && fstat(sv, q)),
        decreases c.no - o,
    {
        if c.ok[o] == k && status_f(c, o, Ghost(sv)) {
            proof { assert(all_rows()(o as int)); }
            return true;
        }
        o = o + 1;
    }
    proof {
        if fdone(sv, all_rows(), k) {
            let q = choose|q: int| 0 <= q < n_o(sv) && all_rows()(q) && #[trigger] ok(sv)[q] == k && fstat(sv, q);
        }
    }
    false
}

/// The term of candidate row `r` (late, supplier `ckey(ci)`): from its order's state when its key is in a set, else
/// from the definitions.
fn row_term(c: &Cols, ms: &Vec<PMap>, ss: &Vec<PState>, pm: u64, r: usize, Ghost(sv): Ghost<StoresView>) -> (w: bool)
    requires
        cols_ok(*c, sv), maps_ok(ms@, pm), ss@.len() == pm + 1, r < c.nl, late(sv, r as int),
        forall|p: int| 0 <= p <= pm ==> pst_ok(sv, ms@[p].km, pm, p, #[trigger] ss@[p], all_rows(), all_rows()),
    ensures forall|v: int| v == ls(sv)[r as int] as int ==> lterm(sv, v, r as int) == if w { 1nat } else { 0nat },
{
    let kk = c.lk[r];
    let k = kk as u64;
    let p = part(pm, k);
    proof { assert(pmap_ok(ms@[p as int])); }
    let km: &KeyMap = &ms[p].km;
    match find(km, k) {
        Some(s) => {
            let st = &ss[p];
            proof {
                assert(pst_ok(sv, *km, pm, p as int, *st, all_rows(), all_rows()));
                assert(slot_ok(sv, *km, *st, s as int, all_rows(), all_rows()));
                lemma_key_back(km.keys@[s as int], kk);
                lemma_row_term(sv, kk, r as int, ls(sv)[r as int] as int, st.seen@[s as int], st.s0@[s as int],
                    st.multi@[s as int], st.hasl@[s as int], st.l0@[s as int], st.lmulti@[s as int], st.fl@[s as int]);
            }
            st.multi[s] && !st.lmulti[s] && st.fl[s]
        },
        None => {
            let (e2, e3) = others(c, r, Ghost(sv));
            let f = order_f_slow(c, kk, Ghost(sv));
            proof { lemma_ofs_fdone(sv, kk); }
            e2 && !e3 && f
        },
    }
}

/// The counts of the candidate rows of `cd` (the candidates of `[lo, hi)`) added to `cnt`, which holds the counts of
/// `[base, lo)`.
fn add_counts(c: &Cols, mr: &SupMap, ms: &Vec<PMap>, ss: &Vec<PState>, pm: u64, cd: &CandOut, lo: usize, hi: usize,
    cnt: &mut Vec<u64>, Ghost(base): Ghost<int>, Ghost(sv): Ghost<StoresView>)
    requires
        cols_ok(*c, sv), sup_ok(*mr, sv), maps_ok(ms@, pm), ss@.len() == pm + 1,
        forall|p: int| 0 <= p <= pm ==> pst_ok(sv, ms@[p].km, pm, p, #[trigger] ss@[p], all_rows(), all_rows()),
        0 <= base <= lo <= hi <= c.nl, cand_ok(sv, *mr, lo as int, hi as int, cd.rows@, cd.cis@),
        old(cnt)@.len() == mr.nsel,
        forall|ci: int| 0 <= ci < mr.nsel ==> #[trigger] old(cnt)@[ci] as int == ksum(sv, ckey(*mr, ci), base, lo as int),
        forall|ci: int| 0 <= ci < mr.nsel ==> #[trigger] old(cnt)@[ci] <= lo - base,
    ensures
        final(cnt)@.len() == mr.nsel,
        forall|ci: int| 0 <= ci < mr.nsel ==> #[trigger] final(cnt)@[ci] as int == ksum(sv, ckey(*mr, ci), base, hi as int),
        forall|ci: int| 0 <= ci < mr.nsel ==> #[trigger] final(cnt)@[ci] <= hi - base,
{
    let rows: &Vec<usize> = &cd.rows;
    let cis: &Vec<usize> = &cd.cis;
    let mut y: usize = lo;
    let mut e: usize = 0;
    while e < rows.len()
        invariant
            cols_ok(*c, sv), sup_ok(*mr, sv), maps_ok(ms@, pm), ss@.len() == pm + 1,
            forall|p: int| 0 <= p <= pm ==> pst_ok(sv, ms@[p].km, pm, p, #[trigger] ss@[p], all_rows(), all_rows()),
            0 <= base <= lo <= hi <= c.nl, cand_ok(sv, *mr, lo as int, hi as int, rows@, cis@),
            e <= rows@.len(), lo <= y <= hi,
            e > 0 ==> y == rows@[e - 1] + 1,
            e == 0 ==> y == lo,
            cnt@.len() == mr.nsel,
            forall|ci: int| 0 <= ci < mr.nsel ==> #[trigger] cnt@[ci] as int == ksum(sv, ckey(*mr, ci), base, y as int),
            forall|ci: int| 0 <= ci < mr.nsel ==> #[trigger] cnt@[ci] <= y - base,
        decreases rows@.len() - e,
    {
        let r = rows[e];
        let ci = cis[e];
        proof {
            assert(late(sv, rows@[e as int] as int) && cis@[e as int] < mr.nsel);
            if e > 0 { assert(rows@[e - 1] < rows@[e as int]); }
            lemma_gap_zero(sv, *mr, lo as int, hi as int, rows@, cis@, e as int, y as int);
            assert forall|cj: int| 0 <= cj < mr.nsel implies #[trigger] cnt@[cj] as int == ksum(sv, ckey(*mr, cj), base, r as int) by {
                lemma_ksum_split(sv, ckey(*mr, cj), base, y as int, r as int);
            }
        }
        let w = row_term(c, ms, ss, pm, r, Ghost(sv));
        let ghost c0 = cnt@;
        if w {
            cnt.set(ci, cnt[ci] + 1);
        }
        proof {
            assert forall|cj: int| 0 <= cj < mr.nsel implies #[trigger] cnt@[cj] as int == ksum(sv, ckey(*mr, cj), base, r + 1) by {
                let v = ckey(*mr, cj);
                assert(ksum(sv, v, base, r + 1) == ksum(sv, v, base, r as int) + lterm(sv, v, r as int));
                if v != ls(sv)[r as int] as int {
                    assert(lterm(sv, v, r as int) == 0);
                } else {
                    lemma_ckey_unique(*mr, sv, cj, ci as int);
                }
            }
            assert forall|cj: int| 0 <= cj < mr.nsel implies #[trigger] cnt@[cj] <= r + 1 - base by {}
        }
        y = r + 1;
        e = e + 1;
    }
    proof {
        lemma_gap_zero(sv, *mr, lo as int, hi as int, rows@, cis@, e as int, y as int);
        assert forall|cj: int| 0 <= cj < mr.nsel implies #[trigger] cnt@[cj] as int == ksum(sv, ckey(*mr, cj), base, hi as int) by {
            lemma_ksum_split(sv, ckey(*mr, cj), base, y as int, hi as int);
        }
    }
}

/// The counts of the candidate rows of the ranges `[lb[t0], lb[t1])` (one count list per task: a task covers several
/// ranges when the lists are large against the rows).
pub struct CountTask {
    pub c: Cols,
    pub m: Arc<SupMap>,
    pub maps: Arc<Vec<PMap>>,
    pub sts: Arc<Vec<PState>>,
    pub cands: Arc<Vec<CandOut>>,
    pub lb: Arc<Vec<usize>>,
    pub t0: usize,
    pub t1: usize,
    pub pm: u64,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for CountTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        let sv = self.sv@;
        &&& cols_ok(self.c, sv)
        &&& sup_ok(*self.m, sv)
        &&& maps_ok(self.maps@, self.pm)
        &&& self.sts@.len() == self.pm + 1
        &&& forall|p: int| 0 <= p <= self.pm ==> pst_ok(sv, self.maps@[p].km, self.pm, p, #[trigger] self.sts@[p], all_rows(), all_rows())
        &&& bnd_ok(self.lb@, self.cands@.len() as int, self.c.nl as int)
        &&& self.t0 <= self.t1 <= self.cands@.len()
        &&& forall|t: int| 0 <= t < self.cands@.len() ==> cand_ok(sv, *self.m, self.lb@[t] as int, self.lb@[t + 1] as int,
                (#[trigger] self.cands@[t]).rows@, self.cands@[t].cis@)
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        &&& out@.len() == self.m.nsel
        &&& forall|ci: int| 0 <= ci < self.m.nsel ==> #[trigger] out@[ci] as int
                == ksum(self.sv@, ckey(*self.m, ci), self.lb@[self.t0 as int] as int, self.lb@[self.t1 as int] as int)
    }

    fn declared_rows(&self) -> (u64, u64) { (self.t0 as u64, self.t1 as u64) }

    fn run(self) -> (out: Vec<u64>) {
        let CountTask { c, m, maps, sts, cands, lb, t0, t1, pm, sv } = self;
        let ghost sv = sv@;
        let mr: &SupMap = &*m;
        let ms: &Vec<PMap> = &*maps;
        let ss: &Vec<PState> = &*sts;
        let ghost base = lb@[t0 as int] as int;
        let mut cnt = zeros_u64(mr.nsel);
        let mut t: usize = t0;
        while t < t1
            invariant
                cols_ok(c, sv), sup_ok(*mr, sv), maps_ok(ms@, pm), ss@.len() == pm + 1,
                forall|p: int| 0 <= p <= pm ==> pst_ok(sv, ms@[p].km, pm, p, #[trigger] ss@[p], all_rows(), all_rows()),
                bnd_ok(lb@, cands@.len() as int, c.nl as int), t0 <= t <= t1, t1 <= cands@.len(), base == lb@[t0 as int],
                forall|u: int| 0 <= u < cands@.len() ==> cand_ok(sv, *mr, lb@[u] as int, lb@[u + 1] as int,
                    (#[trigger] cands@[u]).rows@, cands@[u].cis@),
                cnt@.len() == mr.nsel, base <= lb@[t as int],
                forall|ci: int| 0 <= ci < mr.nsel ==> #[trigger] cnt@[ci] as int == ksum(sv, ckey(*mr, ci), base, lb@[t as int] as int),
                forall|ci: int| 0 <= ci < mr.nsel ==> #[trigger] cnt@[ci] <= lb@[t as int] - base,
            decreases t1 - t,
        {
            proof { assert(lb@[t as int] <= lb@[t + 1] && lb@[t + 1] <= c.nl); }
            add_counts(&c, mr, ms, ss, pm, &cands[t], lb[t], lb[t + 1], &mut cnt, Ghost(base), Ghost(sv));
            t = t + 1;
        }
        cnt
    }
}

/// The rows from `y` (after the candidate `e - 1`) up to the next candidate (or `hi`) add nothing to a selected key.
proof fn lemma_gap_zero(sv: StoresView, m: SupMap, lo: int, hi: int, rows: Seq<usize>, cis: Seq<usize>, e: int, y: int)
    requires
        sup_ok(m, sv), cand_ok(sv, m, lo, hi, rows, cis), 0 <= e <= rows.len(), lo <= y <= hi,
        e > 0 ==> y == rows[e - 1] + 1, e == 0 ==> y == lo,
    ensures
        forall|ci: int| 0 <= ci < m.nsel ==> ksum(sv, #[trigger] ckey(m, ci), y, if e < rows.len() { rows[e] as int } else { hi }) == 0,
        e < rows.len() ==> y <= rows[e],
{
    let z = if e < rows.len() { rows[e] as int } else { hi };
    if e < rows.len() && e > 0 { assert(rows[e - 1] < rows[e]); }
    assert forall|ci: int| 0 <= ci < m.nsel implies ksum(sv, #[trigger] ckey(m, ci), y, z) == 0 by {
        let v = ckey(m, ci);
        assert forall|j: int| y <= j < z implies #[trigger] lterm(sv, v, j) == 0 by {
            if ls(sv)[j] as int == v && lq(sv, j) {
                assert(!unsel(m, ls(sv)[j] as int));
                let x = choose|x: int| 0 <= x < rows.len() && #[trigger] rows[x] == j;
                if x < e {
                    if x < e - 1 { assert(rows[x] < rows[e - 1]); }
                } else if x > e {
                    assert(rows[e] < rows[x]);
                }
            }
        }
        lemma_ksum_zero(sv, v, y, z);
    }
}

// ------------------------------------------------------------------------------------------------ the driver

/// The counts of every selected supplier over all lineitem rows, for any row order.
pub fn hashed_counts(c: &Cols, marc: &Arc<SupMap>, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Vec<Vec<u64>>, WorkerFailure>)
    requires cols_ok(*c, sv), sup_ok(**marc, sv), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(ps) ==> parts_ok(sv, **marc, ps@),
{
    // tasks per row range, and partitions (a power of two, at least the task count)
    // tasks per row range: about 4 per worker (the tasks balance over threads of unequal speed), at least 2^16 rows
    // each
    let by_rows: usize = c.nl >> 16;
    let nt: usize = if by_rows < 1 { 1 } else if by_rows < 4 * workers { by_rows } else { 4 * workers };
    // partitions: at least one per 2^19 lineitem rows (at most 1024), so that one partition's key set and state stay
    // in a core's cache whatever the worker count
    let want: usize = if c.nl >> 19 < 1024 { c.nl >> 19 } else { 1024 };
    let mut np: usize = 1;
    while (np < workers || np < want) && np <= 512
        invariant 1 <= np <= 1024, nt <= 256, workers <= 64, want <= 1024,
        decreases 1024 - np,
    {
        np = np * 2;
    }
    let pm: u64 = (np - 1) as u64;
    let lb = split(c.nl, nt);
    let ob = split(c.no, nt);
    // 1. candidates
    let mut ct: Vec<CandTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv), sup_ok(**marc, sv), t <= nt, nt <= 256, pm < 0x10000, bnd_ok(lb@, nt as int, c.nl as int),
            ct@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] ct@[u]).pre() && ct@[u].c == *c && *ct@[u].m == **marc
                && ct@[u].lo == lb@[u] && ct@[u].hi == lb@[u + 1] && ct@[u].pm == pm && ct@[u].sv@ == sv,
        decreases nt - t,
    {
        proof { assert(lb@[t as int] <= lb@[t + 1]); }
        ct.push(CandTask { c: *c, m: marc.clone(), lo: lb[t], hi: lb[t + 1], pm, sv: Ghost(sv) });
        t = t + 1;
    }
    let ghost ctv = ct@;
    let cands = match fork_join(dispatch, ct) { Ok(v) => v, Err(e) => return Err(e) };
    let ghost cv = cands@;
    proof {
        assert forall|u: int| 0 <= u < nt implies (#[trigger] cv[u]).keys@.len() == pm + 1
            && cand_ok(sv, **marc, lb@[u] as int, lb@[u + 1] as int, cv[u].rows@, cv[u].cis@)
            && lm_ok(sv, lb@[u] as int, lb@[u + 1] as int, cv[u].lms@) by {
            assert(ctv[u].post(cv[u]));
        }
    }
    let carc = Arc::new(cands);
    // 2. key sets
    let mut bt: Vec<BuildTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np, np == pm + 1, pm < 0x10000, carc@ == cv, cv.len() == nt,
            forall|u: int| 0 <= u < nt ==> (#[trigger] cv[u]).keys@.len() == pm + 1,
            bt@.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] bt@[q]).pre() && bt@[q].p == q && bt@[q].pm == pm,
        decreases np - p,
    {
        bt.push(BuildTask { cands: carc.clone(), p, pm });
        p = p + 1;
    }
    let ghost btv = bt@;
    let maps = match fork_join(dispatch, bt) { Ok(v) => v, Err(e) => return Err(e) };
    proof {
        assert forall|q: int| 0 <= q <= pm implies pmap_ok(#[trigger] maps@[q]) by {
            assert(btv[q].post(maps@[q]));
        }
        assert(maps_ok(maps@, pm));
    }
    let ghost mv = maps@;
    let marcs = Arc::new(maps);
    // 3. entries
    let mut et: Vec<EntTask> = Vec::new();
    let mut ot: Vec<OrdTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv), t <= nt, nt <= 256, maps_ok(mv, pm), marcs@ == mv,
            bnd_ok(lb@, nt as int, c.nl as int), bnd_ok(ob@, nt as int, c.no as int),
            carc@ == cv, cv.len() == nt,
            forall|u: int| 0 <= u < nt ==> lm_ok(sv, lb@[u] as int, lb@[u + 1] as int, (#[trigger] cv[u]).lms@),
            et@.len() == t, ot@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] et@[u]).pre() && et@[u].maps@ == mv && et@[u].lo == lb@[u]
                && et@[u].hi == lb@[u + 1] && et@[u].pm == pm && et@[u].sv@ == sv,
            forall|u: int| 0 <= u < t ==> (#[trigger] ot@[u]).pre() && ot@[u].maps@ == mv && ot@[u].lo == ob@[u]
                && ot@[u].hi == ob@[u + 1] && ot@[u].pm == pm && ot@[u].sv@ == sv,
        decreases nt - t,
    {
        proof { assert(lb@[t as int] <= lb@[t + 1] && ob@[t as int] <= ob@[t + 1]); }
        et.push(EntTask { c: *c, maps: marcs.clone(), cands: carc.clone(), t, lo: lb[t], hi: lb[t + 1], pm, sv: Ghost(sv) });
        ot.push(OrdTask { c: *c, maps: marcs.clone(), lo: ob[t], hi: ob[t + 1], pm, sv: Ghost(sv) });
        t = t + 1;
    }
    let ghost (etv, otv) = (et@, ot@);
    let ents = match fork_join(dispatch, et) { Ok(v) => v, Err(e) => return Err(e) };
    let ords = match fork_join(dispatch, ot) { Ok(v) => v, Err(e) => return Err(e) };
    proof {
        assert forall|u: int| 0 <= u < nt implies ent_out_ok(sv, mv, pm, lb@[u] as int, lb@[u + 1] as int, #[trigger] ents@[u]) by {
            assert(etv[u].post(ents@[u]));
        }
        assert forall|u: int| 0 <= u < nt implies ord_out_ok(sv, mv, pm, ob@[u] as int, ob@[u + 1] as int, #[trigger] ords@[u]) by {
            assert(otv[u].post(ords@[u]));
        }
    }
    // 4. per-slot state
    let ghost (ev, ov) = (ents@, ords@);
    let earc = Arc::new(ents);
    let oarc = Arc::new(ords);
    let lbarc = Arc::new(lb);
    let obarc = Arc::new(ob);
    let mut ft: Vec<FoldTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            cols_ok(*c, sv), p <= np, np == pm + 1, maps_ok(mv, pm), marcs@ == mv, earc@ == ev, oarc@ == ov,
            ev.len() == nt, ov.len() == nt, bnd_ok(lbarc@, nt as int, c.nl as int), bnd_ok(obarc@, nt as int, c.no as int),
            forall|u: int| 0 <= u < nt ==> ent_out_ok(sv, mv, pm, lbarc@[u] as int, lbarc@[u + 1] as int, #[trigger] ev[u]),
            forall|u: int| 0 <= u < nt ==> ord_out_ok(sv, mv, pm, obarc@[u] as int, obarc@[u + 1] as int, #[trigger] ov[u]),
            ft@.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] ft@[q]).pre() && ft@[q].maps@ == mv && ft@[q].p == q && ft@[q].pm == pm
                && ft@[q].sv@ == sv,
        decreases np - p,
    {
        ft.push(FoldTask { maps: marcs.clone(), ents: earc.clone(), ords: oarc.clone(), lb: lbarc.clone(), ob: obarc.clone(), p, pm,
            sv: Ghost(sv) });
        p = p + 1;
    }
    let ghost ftv = ft@;
    let sts = match fork_join(dispatch, ft) { Ok(v) => v, Err(e) => return Err(e) };
    proof {
        assert forall|q: int| 0 <= q <= pm implies pst_ok(sv, mv[q].km, pm, q, #[trigger] sts@[q], all_rows(), all_rows()) by {
            assert(ftv[q].post(sts@[q]));
        }
    }
    let ghost sv2 = sts@;
    let sarc = Arc::new(sts);
    // 5. counts: one list per count task; a task covers several ranges when the lists (selected suppliers) are many
    // against the rows, so that all lists together hold at most about `2 * nl` counts
    let nsel = marc.nsel;
    let rows_per_sup: usize = if nsel == 0 { c.nl } else { c.nl / nsel };
    let by_mem: usize = if rows_per_sup < 0x1000_0000 { 2 * rows_per_sup } else { nt };
    let nk: usize = if by_mem < 1 { 1 } else if by_mem < nt { by_mem } else { nt };
    let kb = split(nt, nk);
    let lbarc2 = lbarc.clone();
    let mut kt: Vec<CountTask> = Vec::new();
    let mut x: usize = 0;
    while x < nk
        invariant
            cols_ok(*c, sv), sup_ok(**marc, sv), x <= nk, 1 <= nk <= nt, maps_ok(mv, pm), marcs@ == mv, sarc@ == sv2, sv2.len() == pm + 1,
            forall|q: int| 0 <= q <= pm ==> pst_ok(sv, mv[q].km, pm, q, #[trigger] sv2[q], all_rows(), all_rows()),
            carc@ == cv, cv.len() == nt, lbarc2@ == lbarc@, bnd_ok(lbarc@, nt as int, c.nl as int), bnd_ok(kb@, nk as int, nt as int),
            forall|u: int| 0 <= u < nt ==> cand_ok(sv, **marc, lbarc@[u] as int, lbarc@[u + 1] as int, (#[trigger] cv[u]).rows@, cv[u].cis@),
            kt@.len() == x,
            forall|u: int| 0 <= u < x ==> (#[trigger] kt@[u]).pre() && *kt@[u].m == **marc && kt@[u].lb@ == lbarc@
                && kt@[u].t0 == kb@[u] && kt@[u].t1 == kb@[u + 1] && kt@[u].sv@ == sv,
        decreases nk - x,
    {
        proof { assert(kb@[x as int] <= kb@[x + 1]); }
        kt.push(CountTask { c: *c, m: marc.clone(), maps: marcs.clone(), sts: sarc.clone(), cands: carc.clone(), lb: lbarc2.clone(),
            t0: kb[x], t1: kb[x + 1], pm, sv: Ghost(sv) });
        x = x + 1;
    }
    let ghost ktv = kt@;
    let outs = match fork_join(dispatch, kt) { Ok(v) => v, Err(e) => return Err(e) };
    let mr: &SupMap = &**marc;
    proof {
        let b = Seq::new((nk + 1) as nat, |u: int| lbarc@[kb@[u] as int]);
        assert forall|u: int| 0 <= u < nk implies b[u] <= #[trigger] b[u + 1] by {
            assert(kb@[u] <= kb@[u + 1]);
            lemma_bnd_le(lbarc@, nt as int, c.nl as int, kb@[u] as int, kb@[u + 1] as int);
        }
        assert(bnd_ok(b, nk as int, n_l(sv)));
        assert forall|u: int| 0 <= u < outs@.len() implies (#[trigger] outs@[u])@.len() >= marc.nsel by {
            assert(ktv[u].post(outs@[u]));
        }
        assert forall|u: int, ci: int| 0 <= u < outs@.len() && 0 <= ci < marc.nsel
            implies #[trigger] outs@[u]@[ci] as int == ksum(sv, ckey(**marc, ci), b[u] as int, b[u + 1] as int) by {
            assert(ktv[u].post(outs@[u]));
        }
        lemma_parts_ranges(sv, *mr, outs@, b);
    }
    Ok(outs)
}

/// The range bounds ascend.
pub proof fn lemma_bnd_le(b: Seq<usize>, nt: int, n: int, s: int, t: int)
    requires bnd_ok(b, nt, n), 0 <= s <= t <= nt,
    ensures b[s] <= b[t],
    decreases t - s,
{
    if s < t {
        lemma_bnd_le(b, nt, n, s, t - 1);
        assert(b[t - 1] <= b[(t - 1) + 1]);
    }
}

} // verus!
