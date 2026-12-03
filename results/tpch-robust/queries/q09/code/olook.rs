//! The orders row of an order key, and the year of an order date.
//!
//! One parallel pass over the orders (`OPassTask`) finds whether the order keys strictly increase in row order,
//! the largest distance between a row and the row that a straight line through the first and last keys predicts
//! for its key (`mguess`), and the smallest and largest order dates. Increasing keys: a key's row is searched by
//! bisection inside `guess ± err` (`OModel`; one or two cache lines when the keys are evenly spread, `log n` steps
//! at worst). Keys that increase up to some row and not after it (rows appended or rewritten out of key order at
//! the end of the table): the model over that sorted prefix and a hash index of the rows after it (`orders_split`,
//! when the unsorted rest is at most a quarter of the orders). Keys in several sorted runs (key-range chunks loaded
//! in another order, maybe followed by rewritten rows): the runs between the descents are cut into at most
//! `MAX_RUNS` pieces whose key ranges do not interleave, each piece gets its own checked model, a key's piece is
//! found by bisection over the pieces' first keys, and the rows after the pieces (at most a quarter) get a hash
//! index (`orders_runs`). Other keys: a hash index (`common::hindex`). Nothing about the key values is assumed: the
//! runs and pieces are hints, and every piece's increase, model error and key order are checked before use.
//! Years (`YTab`): a table of the year of every day between the smallest and the largest order date when that
//! span is at most `2^20` days, else the year computed per date; years are table offsets from the first date's year.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::lines::*;
use crate::agent::columns::*;
use crate::agent::nations::day_year_exec;
use crate::agent::common::split::*;
use crate::agent::common::hindex::*;
use crate::agent::common::civil::day_year_nu;

verus! {

/// The line through the first and last keys: the predicted row of `key` is `(key - kmin) * mul / 2^32`, at most
/// `no - 1`.
#[derive(Clone, Copy)]
pub struct OModel {
    pub kmin: i64,
    pub kmax: i64,
    pub mul: u64,
    pub err: u64,
    pub no: usize,
}

pub open spec fn mguess(m: OModel, key: int) -> int {
    let g = if key <= m.kmin { 0 } else { (key - m.kmin) * (m.mul as int) / 0x1_0000_0000 };
    if g >= m.no { m.no - 1 } else { g }
}

/// Strictly increasing keys.
pub open spec fn incr(k: Seq<i64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < k.len() ==> k[i] < k[j]
}

/// The model is exact up to `err` rows on increasing keys.
pub open spec fn model_ok(m: OModel, k: Seq<i64>) -> bool {
    &&& incr(k) && k.len() == m.no && 1 <= m.no && m.no < 0x100_0000_0000 && m.mul <= 0x1_0000_0000
    &&& m.kmin == k[0] && m.kmax == k[m.no - 1] && m.err < 0x100_0000_0000
    &&& forall|r: int| 0 <= r < m.no ==> mguess(m, #[trigger] k[r] as int) - m.err <= r <= mguess(m, k[r] as int) + m.err
}

fn mguess_exec(m: &OModel, key: i64) -> (g: usize)
    requires 1 <= m.no, m.mul <= 0x1_0000_0000,
    ensures g as int == mguess(*m, key as int), g < m.no,
    no_unwind
{
    let g: u128 = if key <= m.kmin { 0 } else {
        let d = (key as i128 - m.kmin as i128) as u128;
        proof {
            assert(d < 0x1_0000_0000_0000_0000);
            assert(d * (m.mul as int) <= 0x1_0000_0000_0000_0000 * 0x1_0000_0000) by (nonlinear_arith)
                requires d < 0x1_0000_0000_0000_0000, m.mul <= 0x1_0000_0000, 0 <= d;
        }
        (d * m.mul as u128) / 0x1_0000_0000
    };
    if g >= m.no as u128 { m.no - 1 } else { g as usize }
}

/// The row of `key` in increasing keys `k` (bisection inside the model's window).
fn model_find(m: &OModel, k: &[i64], key: i64) -> (r: Option<usize>)
    requires model_ok(*m, k@),
    ensures
        r matches Some(o) ==> o < k@.len() && k@[o as int] == key,
        r is None ==> !has_key(k@, key),
    no_unwind
{
    if key < m.kmin || key > m.kmax {
        proof {
            if has_key(k@, key) {
                let j = choose|j: int| 0 <= j < k@.len() && #[trigger] k@[j] == key;
                if j > 0 { assert(k@[0] < k@[j]); }
                if j < m.no - 1 { assert(k@[j] < k@[m.no - 1]); }
            }
        }
        return None;
    }
    let g = mguess_exec(m, key);
    let mut a: usize = if g as u64 >= m.err { g - m.err as usize } else { 0 };
    let mut b: usize = if (g as u64) + m.err + 1 >= m.no as u64 { m.no } else { g + m.err as usize + 1 };
    while a < b
        invariant
            model_ok(*m, k@), g as int == mguess(*m, key as int), a <= b <= m.no,
            forall|r: int| 0 <= r < m.no && #[trigger] k@[r] == key ==> a <= r < b,
        decreases b - a,
    {
        let mid = a + (b - a) / 2;
        let x = k[mid];
        if x < key {
            proof {
                assert forall|r: int| 0 <= r < m.no && #[trigger] k@[r] == key implies mid + 1 <= r < b by {
                    if r <= mid { if r < mid { assert(k@[r] < k@[mid as int]); } }
                }
            }
            a = mid + 1;
        } else if x > key {
            proof {
                assert forall|r: int| 0 <= r < m.no && #[trigger] k@[r] == key implies a <= r < mid by {
                    if r >= mid { if r > mid { assert(k@[mid as int] < k@[r]); } }
                }
            }
            b = mid;
        } else {
            return Some(mid);
        }
    }
    proof {
        if has_key(k@, key) {
            let j = choose|j: int| 0 <= j < k@.len() && #[trigger] k@[j] == key;
            assert(mguess(*m, key as int) - m.err <= j <= mguess(*m, key as int) + m.err);
        }
    }
    None
}

// ------------------------------------------------------------------------------------------------ the orders pass

/// Result of one range of the orders pass.
pub struct OPass {
    pub incr: bool,
    /// The first row of the range whose key is not above the key of the row before it (`hi` when none).
    pub fd: usize,
    pub err: u64,
    pub dmin: i32,
    pub dmax: i32,
}

/// The orders pass over rows `lo..hi`: increasing keys from row `lo - 1`, the model's largest error, the dates' range.
pub struct OPassTask {
    pub c: Cols,
    pub m: OModel,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
}

pub open spec fn opass_ok(o: OPass, okey: Seq<i64>, odate: Seq<i32>, m: OModel, lo: int, hi: int) -> bool {
    &&& o.incr ==> forall|i: int| lo <= i < hi && i >= 1 ==> #[trigger] okey[i - 1] < okey[i]
    &&& lo <= o.fd <= hi
    &&& forall|i: int| lo <= i < o.fd && i >= 1 ==> #[trigger] okey[i - 1] < okey[i]
    &&& o.incr ==> forall|r: int| lo <= r < hi ==> mguess(m, #[trigger] okey[r] as int) - o.err <= r <= mguess(m, okey[r] as int) + o.err
    &&& forall|r: int| lo <= r < hi ==> o.dmin <= #[trigger] odate[r] <= o.dmax
    &&& o.err < 0x100_0000_0000
}

/// The ranges' results combined: every date in `dmin..=dmax`; increasing keys within `err` of the model.
pub proof fn lemma_pass_all(okey: Seq<i64>, odate: Seq<i32>, m: OModel, outs: Seq<OPass>, no: int, k: int,
    err: u64, dmin: i32, dmax: i32, inc: bool)
    requires
        no == okey.len() && no == odate.len(), no >= 1, k >= 1, outs.len() == k,
        forall|q: int| 0 <= q < k ==> #[trigger] opass_ok(outs[q], okey, odate, m, split(no, k, q), split(no, k, q + 1)),
        forall|q: int| 0 <= q < k ==> (#[trigger] outs[q]).err <= err && dmin <= outs[q].dmin && outs[q].dmax <= dmax
            && (inc ==> outs[q].incr),
    ensures
        forall|q: int| 0 <= q < no ==> dmin <= #[trigger] odate[q] <= dmax,
        inc ==> incr(okey),
        inc ==> forall|r: int| 0 <= r < no ==> mguess(m, #[trigger] okey[r] as int) - err <= r <= mguess(m, okey[r] as int) + err,
{
    lemma_split(no, k, 0, k);
    assert forall|q: int| 0 <= q < no implies dmin <= #[trigger] odate[q] <= dmax by {
        let (t, _i) = lemma_split_find(no, k, q, 0, k);
        assert(opass_ok(outs[t], okey, odate, m, split(no, k, t), split(no, k, t + 1)));
    }
    if inc {
        assert forall|i: int| 1 <= i < okey.len() implies #[trigger] okey[i - 1] < okey[i] by {
            let (t, _x) = lemma_split_find(no, k, i, 0, k);
            assert(opass_ok(outs[t], okey, odate, m, split(no, k, t), split(no, k, t + 1)));
        }
        lemma_adj_incr(okey);
        assert forall|r: int| 0 <= r < no implies mguess(m, #[trigger] okey[r] as int) - err <= r <= mguess(m, okey[r] as int) + err by {
            let (t, _x) = lemma_split_find(no, k, r, 0, k);
            assert(opass_ok(outs[t], okey, odate, m, split(no, k, t), split(no, k, t + 1)));
        }
    }
}

impl WorkerTask for OPassTask {
    type Output = OPass;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@) && self.lo <= self.hi <= self.c.no && 1 <= self.m.no == self.c.no && self.c.no < 0x100_0000_0000
        &&& self.m.mul <= 0x1_0000_0000
    }

    open spec fn post(&self, out: OPass) -> bool {
        opass_ok(out, self.c.okey@, self.c.odate@, self.m, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: OPass) {
        let OPassTask { c, m, lo, hi, sv } = self;
        let mut inc = true;
        let mut fd = hi;
        let mut err: u64 = 0;
        let mut dmin: i32 = i32::MAX;
        let mut dmax: i32 = i32::MIN;
        let mut r = lo;
        while r < hi
            invariant
                cols_ok(c, sv@), lo <= r <= hi <= c.no, 1 <= m.no == c.no, c.no < 0x100_0000_0000, err < 0x100_0000_0000,
                m.mul <= 0x1_0000_0000,
                inc ==> forall|i: int| lo <= i < r && i >= 1 ==> #[trigger] c.okey@[i - 1] < c.okey@[i],
                lo <= fd <= hi, inc ==> fd == hi, !inc ==> fd < r,
                forall|i: int| lo <= i < r && i < fd && i >= 1 ==> #[trigger] c.okey@[i - 1] < c.okey@[i],
                forall|q: int| lo <= q < r ==> mguess(m, #[trigger] c.okey@[q] as int) - err <= q <= mguess(m, c.okey@[q] as int) + err,
                forall|q: int| lo <= q < r ==> dmin <= #[trigger] c.odate@[q] <= dmax,
            decreases hi - r,
        {
            let k = c.okey[r];
            if r > 0 {
                if c.okey[r - 1] >= k {
                    if inc { fd = r; }
                    inc = false;
                }
            }
            let g = mguess_exec(&m, k);
            let e: u64 = if g >= r { (g - r) as u64 } else { (r - g) as u64 };
            if e > err { err = e; }
            let d = c.odate[r];
            if d < dmin { dmin = d; }
            if d > dmax { dmax = d; }
            r = r + 1;
        }
        OPass { incr: inc, fd, err, dmin, dmax }
    }
}

/// Adjacent keys increasing: all keys increasing.
pub proof fn lemma_adj_incr(k: Seq<i64>)
    requires forall|i: int| 1 <= i < k.len() ==> #[trigger] k[i - 1] < k[i],
    ensures incr(k),
{
    assert forall|i: int, j: int| 0 <= i < j < k.len() implies k[i] < k[j] by {
        lemma_adj_incr_from(k, i, j);
    }
}

proof fn lemma_adj_incr_from(k: Seq<i64>, i: int, j: int)
    requires forall|x: int| 1 <= x < k.len() ==> #[trigger] k[x - 1] < k[x], 0 <= i < j < k.len(),
    ensures k[i] < k[j],
    decreases j - i,
{
    assert(k[j - 1] < k[j]);
    if j - 1 > i { lemma_adj_incr_from(k, i, j - 1); }
}

/// The orders lookup.
pub enum OLook {
    Model(OModel),
    Hash(HIndex),
    /// An index of the orders whose key passes the bit filter `fb` (`fpass`): it finds the keys that pass.
    Sub { h: HIndex, fb: Arc<Vec<u64>> },
    /// The model over the sorted first `p` rows (`pre`) and a hash index of the `nt` rows after them (`tail`).
    Split { m: OModel, p: usize, pre: &'static [i64], tail: &'static [i64], nt: usize, h: HIndex },
    /// Sorted runs with disjoint key ranges over the first `p` rows (in key order) and, when `nt > 0`, a hash index of
    /// the `nt` rows after them (`tail`).
    Runs { rs: Vec<ORun>, p: usize, tail: &'static [i64], nt: usize, h: Option<HIndex> },
}

/// The source of the hash index of the rows after a sorted prefix.
pub open spec fn tail_src(tail: &'static [i64], nt: usize) -> KeySrc { KeySrc::Cols { k1: tail, k2: tail, n: nt } }

/// The source of a filtered orders index.
pub open spec fn osub_src(c: Cols, fb: Arc<Vec<u64>>) -> KeySrc { KeySrc::FCols { k: c.okey, n: c.no, fb } }

/// The lookup answers for `key`: every lookup but a filtered one, which answers the keys that pass its filter.
pub open spec fn ol_covers(ol: OLook, key: i64) -> bool {
    match ol {
        OLook::Sub { h, fb } => fpass(fb@, key),
        _ => true,
    }
}

/// A filtered lookup with filter `fb`.
pub open spec fn ol_sub_of(ol: OLook, fb: Seq<u64>) -> bool {
    match ol {
        OLook::Sub { h, fb: f2 } => f2@ == fb,
        _ => false,
    }
}

/// The lookup answers every key.
pub open spec fn ol_full(ol: OLook) -> bool {
    match ol {
        OLook::Sub { h, fb } => false,
        _ => true,
    }
}

pub open spec fn olook_ok(ol: OLook, c: Cols) -> bool {
    match ol {
        OLook::Model(m) => model_ok(m, c.okey@),
        OLook::Hash(h) => hidx_ok(h, KeySrc::Cols { k1: c.okey, k2: c.okey, n: c.no }) && c.no < ID_LIMIT
            && c.okey@.len() == c.no,
        OLook::Sub { h, fb } => hidx_ok(h, osub_src(c, fb)) && ks_wf(osub_src(c, fb)),
        OLook::Split { m, p, pre, tail, nt, h } => model_ok(m, pre@) && c.okey@.len() == c.no && p + nt == c.no
            && pre@ == c.okey@.subrange(0, p as int) && tail@ == c.okey@.subrange(p as int, c.no as int)
            && hidx_ok(h, tail_src(tail, nt)) && ks_wf(tail_src(tail, nt)),
        OLook::Runs { rs, p, tail, nt, h } => runs_ok(rs@, c.okey@, p as int) && c.okey@.len() == c.no && p + nt == c.no
            && tail@ == c.okey@.subrange(p as int, c.no as int)
            && match h { Some(h) => hidx_ok(h, tail_src(tail, nt)) && ks_wf(tail_src(tail, nt)), None => nt == 0 },
    }
}

/// `olook_find` over sorted runs and the rest after them (out of line: the model lookup stays small).
#[inline(never)]
fn runs_find(ol: &OLook, c: &Cols, key: i64) -> (r: Option<usize>)
    requires olook_ok(*ol, *c), ol is Runs,
    ensures
        r matches Some(o) ==> o < c.okey@.len() && c.okey@[o as int] == key,
        r is None ==> !has_key(c.okey@, key),
    no_unwind
{
    match ol {
        OLook::Runs { rs, p, tail, nt, h } => {
            let pick = runs_pick(rs, key);
            match pick {
                Some(i) => {
                    let r = rs[i];
                    proof { assert(orun_ok(rs@[i as int], c.okey@, *p as int)); }
                    match model_find(&r.m, r.k, key) {
                        Some(o) => {
                            proof { assert(r.k@[o as int] == c.okey@[r.s + o as int]); }
                            return Some(r.s + o);
                        },
                        None => {
                            proof { lemma_runs_miss(rs@, c.okey@, *p as int, key, pick); }
                        },
                    }
                },
                None => {
                    proof { lemma_runs_miss(rs@, c.okey@, *p as int, key, pick); }
                },
            }
            match h {
                Some(h) => {
                    let ks = KeySrc::Cols { k1: *tail, k2: *tail, n: *nt };
                    match find(h, &ks, key, key) {
                        Some(id) => {
                            proof { assert(tail@[id as int] == c.okey@[*p + id as int]); }
                            Some(*p + id as usize)
                        },
                        None => {
                            proof {
                                if has_key(c.okey@, key) {
                                    let j = choose|j: int| 0 <= j < c.okey@.len() && #[trigger] c.okey@[j] == key;
                                    if j >= *p {
                                        assert(tail@[j - *p] == key);
                                        assert(ks_valid(ks, j - *p));
                                    }
                                }
                            }
                            None
                        },
                    }
                },
                None => {
                    proof {
                        if has_key(c.okey@, key) {
                            let j = choose|j: int| 0 <= j < c.okey@.len() && #[trigger] c.okey@[j] == key;
                        }
                    }
                    None
                },
            }
        },
        _ => None,
    }
}

/// The orders row holding `key`.
pub fn olook_find(ol: &OLook, c: &Cols, key: i64) -> (r: Option<usize>)
    requires olook_ok(*ol, *c),
    ensures
        r matches Some(o) ==> o < c.okey@.len() && c.okey@[o as int] == key,
        r is None && ol_covers(*ol, key) ==> !has_key(c.okey@, key),
    no_unwind
{
    match ol {
        OLook::Model(m) => model_find(m, c.okey, key),
        OLook::Hash(h) => {
            let ks = KeySrc::Cols { k1: c.okey, k2: c.okey, n: c.no };
            match find(h, &ks, key, key) {
                Some(id) => Some(id as usize),
                None => {
                    proof {
                        if has_key(c.okey@, key) {
                            let j = choose|j: int| 0 <= j < c.okey@.len() && #[trigger] c.okey@[j] == key;
                            assert(ks_valid(ks, j));
                        }
                    }
                    None
                },
            }
        }
        OLook::Sub { h, fb } => {
            // the source stays ghost: a lookup shares nothing that its thread would write (no handle clone)
            let ghost ks = osub_src(*c, *fb);
            match find_k(h, c.okey, Ghost(ks), key) {
                Some(id) => Some(id as usize),
                None => {
                    proof {
                        if has_key(c.okey@, key) && fpass(fb@, key) {
                            let j = choose|j: int| 0 <= j < c.okey@.len() && #[trigger] c.okey@[j] == key;
                            assert(ks_valid(ks, j));
                        }
                    }
                    None
                },
            }
        }
        OLook::Split { m, p, pre, tail, nt, h } => {
            match model_find(m, *pre, key) {
                Some(o) => {
                    proof { assert(pre@[o as int] == c.okey@[o as int]); }
                    Some(o)
                },
                None => {
                    let ks = KeySrc::Cols { k1: *tail, k2: *tail, n: *nt };
                    match find(h, &ks, key, key) {
                        Some(id) => {
                            proof { assert(tail@[id as int] == c.okey@[*p + id as int]); }
                            Some(*p + id as usize)
                        },
                        None => {
                            proof {
                                if has_key(c.okey@, key) {
                                    let j = choose|j: int| 0 <= j < c.okey@.len() && #[trigger] c.okey@[j] == key;
                                    if j < *p {
                                        assert(pre@[j] == key);
                                    } else {
                                        assert(tail@[j - *p] == key);
                                        assert(ks_valid(ks, j - *p));
                                    }
                                }
                            }
                            None
                        },
                    }
                },
            }
        }
        OLook::Runs { rs, p, tail, nt, h } => runs_find(ol, c, key),
    }
}

/// `olook_touch` over sorted runs (out of line).
#[inline(never)]
fn runs_touch(rs: &Vec<ORun>, c: &Cols, p: usize, key: i64) -> (t: u64)
    requires forall|i: int| 0 <= i < rs@.len() ==> #[trigger] orun_ok(rs@[i], c.okey@, p as int),
    no_unwind
{
    match runs_pick(rs, key) {
        Some(i) => {
            let r = rs[i];
            proof { assert(orun_ok(rs@[i as int], c.okey@, p as int)); }
            let g = mguess_exec(&r.m, key);
            r.k[g] as u64
        },
        None => 0,
    }
}

/// A read near the orders row of `key` (no meaning: it brings the cache line in before `olook_find`).
pub fn olook_touch(ol: &OLook, c: &Cols, key: i64) -> (t: u64)
    requires olook_ok(*ol, *c),
    no_unwind
{
    match ol {
        OLook::Model(m) => {
            let g = mguess_exec(m, key);
            c.okey[g] as u64
        },
        OLook::Hash(h) => {
            let ks = KeySrc::Cols { k1: c.okey, k2: c.okey, n: c.no };
            touch(h, &ks, key, key)
        },
        OLook::Sub { h, fb } => touch_g(h, Ghost(osub_src(*c, *fb)), key, key),
        OLook::Split { m, p, pre, tail, nt, h } => {
            let g = mguess_exec(m, key);
            pre[g] as u64
        },
        OLook::Runs { rs, p, tail, nt, h } => runs_touch(rs, c, *p, key),
    }
}

/// The orders pass (`c.no >= 1`): the model when the order keys increase, the order dates' range, and the length
/// `p` of the longest first rows whose keys increase.
pub fn orders_pass(c: &Cols, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Option<(Option<OModel>, i32, i32, usize)>, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, c.no >= 1,
    ensures r matches Ok(Some((om, dmin, dmax, p))) ==> (om matches Some(m) ==> model_ok(m, c.okey@))
        && forall|q: int| 0 <= q < c.no ==> dmin <= #[trigger] c.odate@[q] <= dmax,
        r matches Ok(Some((om, dmin, dmax, p))) ==> p <= c.no && forall|i: int| 1 <= i < p ==> #[trigger] c.okey@[i - 1] < c.okey@[i],
{
    let no = c.no;
    if no as u64 >= 0x100_0000_0000u64 {
        return Ok(None);
    }
    let kmin = c.okey[0];
    let kmax = c.okey[no - 1];
    let range: u128 = if kmax >= kmin { (kmax as i128 - kmin as i128) as u128 + 1 } else { 1 };
    let mut mul: u128 = ((no as u128) * 0x1_0000_0000) / range;
    if mul > 0x1_0000_0000 { mul = 0x1_0000_0000; }
    let m0 = OModel { kmin, kmax, mul: mul as u64, err: 0, no };
    let k = { let w = no / 0x1_0000 + 1; if w < workers { w } else { workers } };
    let mut tasks: Vec<OPassTask> = Vec::new();
    let mut t: usize = 0;
    while t < k
        invariant t <= k, 1 <= k <= MAX_WORKERS, tasks@.len() == t, cols_ok(*c, sv), no == c.no, 1 <= no < 0x100_0000_0000,
            m0.no == no, m0.mul <= 0x1_0000_0000,
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).pre() && tasks@[j].c == *c && tasks@[j].m == m0
                && tasks@[j].lo == split(no as int, k as int, j) && tasks@[j].hi == split(no as int, k as int, j + 1),
        decreases k - t,
    {
        proof { lemma_split(no as int, k as int, t as int, t + 1); lemma_split(no as int, k as int, t + 1, k as int); }
        let lo = split_exec(no, k, t);
        let hi = split_exec(no, k, t + 1);
        tasks.push(OPassTask { c: *c, m: m0, lo, hi, sv: Ghost(sv) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match run_tasks(tasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    let mut inc = true;
    let mut err: u64 = 0;
    let mut dmin: i32 = i32::MAX;
    let mut dmax: i32 = i32::MIN;
    let ghost os = outs@;
    proof {
        assert forall|q: int| 0 <= q < k implies #[trigger] opass_ok(os[q], c.okey@, c.odate@, m0, split(no as int, k as int, q),
            split(no as int, k as int, q + 1)) by { assert(tv[q].post(outs@[q])); }
        assert forall|q: int| 0 <= q < k implies (#[trigger] os[q]).err < 0x100_0000_0000 by {
            assert(opass_ok(os[q], c.okey@, c.odate@, m0, split(no as int, k as int, q), split(no as int, k as int, q + 1)));
        }
    }
    // the first descent: the first range's first descent row, if some range has one
    let mut p: usize = no;
    let mut found = false;
    let mut j: usize = 0;
    while j < k
        invariant
            j <= k, outs@.len() == k, os == outs@, err < 0x100_0000_0000, no == c.no, 1 <= k <= MAX_WORKERS,
            cols_ok(*c, sv), c.okey@.len() == no,
            forall|q: int| 0 <= q < k ==> (#[trigger] os[q]).err < 0x100_0000_0000,
            forall|q: int| 0 <= q < k ==> #[trigger] opass_ok(os[q], c.okey@, c.odate@, m0, split(no as int, k as int, q),
                split(no as int, k as int, q + 1)),
            forall|q: int| 0 <= q < j ==> (#[trigger] os[q]).err <= err && dmin <= os[q].dmin && os[q].dmax <= dmax
                && (inc ==> os[q].incr),
            p <= no,
            !found ==> forall|i: int| 1 <= i < split(no as int, k as int, j as int) ==> #[trigger] c.okey@[i - 1] < c.okey@[i],
            found ==> forall|i: int| 1 <= i < p ==> #[trigger] c.okey@[i - 1] < c.okey@[i],
        decreases k - j,
    {
        let o = &outs[j];
        proof {
            lemma_split(no as int, k as int, j as int, j + 1);
            lemma_split(no as int, k as int, j + 1, k as int);
            assert(opass_ok(os[j as int], c.okey@, c.odate@, m0, split(no as int, k as int, j as int), split(no as int, k as int, j + 1)));
        }
        let hij = split_exec(no, k, j + 1);
        if !found {
            if o.fd < hij {
                proof {
                    assert forall|i: int| 1 <= i < o.fd implies #[trigger] c.okey@[i - 1] < c.okey@[i] by {
                        if i >= split(no as int, k as int, j as int) {}
                    }
                }
                p = o.fd;
                found = true;
            } else {
                proof {
                    assert forall|i: int| 1 <= i < split(no as int, k as int, j + 1) implies #[trigger] c.okey@[i - 1] < c.okey@[i] by {
                        if i >= split(no as int, k as int, j as int) {}
                    }
                }
            }
        }
        if !o.incr { inc = false; }
        if o.err > err { err = o.err; }
        if o.dmin < dmin { dmin = o.dmin; }
        if o.dmax > dmax { dmax = o.dmax; }
        j = j + 1;
    }
    proof {
        lemma_pass_all(c.okey@, c.odate@, m0, os, no as int, k as int, err, dmin, dmax, inc);
    }
    proof { lemma_split(no as int, k as int, 0, k as int); }
    if inc && kmax >= kmin {
        let m = OModel { kmin, kmax, mul: mul as u64, err, no };
        proof {
            assert forall|r: int| 0 <= r < m.no implies mguess(m, #[trigger] c.okey@[r] as int) - m.err <= r <= mguess(m, c.okey@[r] as int) + m.err by {
                assert(mguess(m, c.okey@[r] as int) == mguess(m0, c.okey@[r] as int));
            }
        }
        return Ok(Some((Some(m), dmin, dmax, p)));
    }
    Ok(Some((None, dmin, dmax, p)))
}

/// The hash index of the order keys.
pub fn orders_hash(c: &Cols, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Option<OLook>, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some(ol)) ==> olook_ok(ol, *c) && ol_full(ol),
{
    if c.no as u64 >= 0xFF_FFFF_FFFFu64 {
        return Ok(None);
    }
    assert(c.okey@.len() == c.no);
    let ks = KeySrc::Cols { k1: c.okey, k2: c.okey, n: c.no };
    match build(ks, workers, dispatch) {
        Ok(Some(h)) => Ok(Some(OLook::Hash(h))),
        Ok(None) => Ok(None),
        Err(e) => Err(e),
    }
}

/// The index of the orders whose key passes the filter `fb`.
pub fn orders_sub(c: &Cols, fb: Arc<Vec<u64>>, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Option<OLook>, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some(ol)) ==> olook_ok(ol, *c) && ol_sub_of(ol, fb@),
{
    if c.no as u64 >= 0xFF_FFFF_FFFFu64 || fb.len() >= 0x100_0000 {
        return Ok(None);
    }
    assert(c.okey@.len() == c.no);
    let ks = KeySrc::FCols { k: c.okey, n: c.no, fb: fb.clone() };
    match build(ks, workers, dispatch) {
        Ok(Some(h)) => Ok(Some(OLook::Sub { h, fb })),
        Ok(None) => Ok(None),
        Err(e) => Err(e),
    }
}

// ------------------------------------------------------------------------------------------------ sorted prefix

/// The model's largest error over rows `lo..hi` of the keys `k` (the model's rows).
pub struct MErrTask {
    pub k: &'static [i64],
    pub m: OModel,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for MErrTask {
    type Output = u64;

    open spec fn pre(&self) -> bool {
        &&& self.lo <= self.hi <= self.k@.len() && 1 <= self.m.no && self.m.no == self.k@.len()
        &&& self.m.no < 0x100_0000_0000 && self.m.mul <= 0x1_0000_0000
    }

    open spec fn post(&self, e: u64) -> bool {
        &&& e < 0x100_0000_0000
        &&& forall|r: int| self.lo <= r < self.hi ==> mguess(self.m, #[trigger] self.k@[r] as int) - e <= r <= mguess(self.m, self.k@[r] as int) + e
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (e: u64) {
        let MErrTask { k, m, lo, hi } = self;
        let mut err: u64 = 0;
        let mut r = lo;
        while r < hi
            invariant
                lo <= r <= hi <= k@.len(), 1 <= m.no == k@.len(), m.no < 0x100_0000_0000, err < 0x100_0000_0000,
                m.mul <= 0x1_0000_0000,
                forall|q: int| lo <= q < r ==> mguess(m, #[trigger] k@[q] as int) - err <= q <= mguess(m, k@[q] as int) + err,
            decreases hi - r,
        {
            let g = mguess_exec(&m, k[r]);
            let e: u64 = if g >= r { (g - r) as u64 } else { (r - g) as u64 };
            if e > err { err = e; }
            r = r + 1;
        }
        err
    }
}

/// Orders whose keys increase over the first `p` rows and not after them: the model over those rows and a hash index
/// of the rest, when the rest is at most a quarter of the orders (`None` otherwise: the caller's lookups).
pub fn orders_split(c: &Cols, p: usize, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Option<OLook>, WorkerFailure>)
    requires
        cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, c.no >= 1, p <= c.no,
        forall|i: int| 1 <= i < p ==> #[trigger] c.okey@[i - 1] < c.okey@[i],
    ensures r matches Ok(Some(ol)) ==> olook_ok(ol, *c) && ol_full(ol),
{
    let no = c.no;
    if no as u64 >= 0x100_0000_0000u64 || p < 2 || no - p > no / 4 {
        return Ok(None);
    }
    assert(c.okey@.len() == no);
    let (pre, tail) = c.okey.split_at(p);
    proof {
        assert forall|i: int| 1 <= i < pre@.len() implies #[trigger] pre@[i - 1] < pre@[i] by {
            assert(pre@[i - 1] == c.okey@[i - 1] && pre@[i] == c.okey@[i]);
        }
        lemma_adj_incr(pre@);
    }
    let kmin = pre[0];
    let kmax = pre[p - 1];
    proof { assert(pre@[0] < pre@[p - 1]); }
    let range: u128 = (kmax as i128 - kmin as i128) as u128 + 1;
    let mut mul: u128 = ((p as u128) * 0x1_0000_0000) / range;
    if mul > 0x1_0000_0000 { mul = 0x1_0000_0000; }
    let m0 = OModel { kmin, kmax, mul: mul as u64, err: 0, no: p };
    let k = { let w = p / 0x1_0000 + 1; if w < workers { w } else { workers } };
    let mut tasks: Vec<MErrTask> = Vec::new();
    let mut t: usize = 0;
    while t < k
        invariant t <= k, 1 <= k <= MAX_WORKERS, tasks@.len() == t, 2 <= p < 0x100_0000_0000, pre@.len() == p,
            m0.no == p, m0.mul <= 0x1_0000_0000,
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).pre() && tasks@[j].k@ == pre@ && tasks@[j].m == m0
                && tasks@[j].lo == split(p as int, k as int, j) && tasks@[j].hi == split(p as int, k as int, j + 1),
        decreases k - t,
    {
        proof { lemma_split(p as int, k as int, t as int, t + 1); lemma_split(p as int, k as int, t + 1, k as int); }
        let lo = split_exec(p, k, t);
        let hi = split_exec(p, k, t + 1);
        tasks.push(MErrTask { k: pre, m: m0, lo, hi });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match run_tasks(tasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    let ghost os = outs@;
    let mut err: u64 = 0;
    let mut j: usize = 0;
    while j < k
        invariant
            j <= k, outs@.len() == k, os == outs@, err < 0x100_0000_0000,
            forall|q: int| 0 <= q < k ==> #[trigger] tv[q].post(os[q]),
            forall|q: int| 0 <= q < j ==> #[trigger] os[q] <= err,
        decreases k - j,
    {
        proof { assert(tv[j as int].post(os[j as int])); }
        if outs[j] > err { err = outs[j]; }
        j = j + 1;
    }
    let m = OModel { kmin, kmax, mul: mul as u64, err, no: p };
    proof {
        lemma_split(p as int, k as int, 0, k as int);
        assert forall|r: int| 0 <= r < m.no implies mguess(m, #[trigger] pre@[r] as int) - m.err <= r <= mguess(m, pre@[r] as int) + m.err by {
            let (q, _x) = lemma_split_find(p as int, k as int, r, 0, k as int);
            assert(tv[q].post(os[q]));
            assert(os[q] <= err);
            assert(mguess(m, pre@[r] as int) == mguess(m0, pre@[r] as int));
        }
        assert(model_ok(m, pre@));
    }
    let nt = no - p;
    let ks = KeySrc::Cols { k1: tail, k2: tail, n: nt };
    proof { assert(ks_wf(ks)); }
    match build(ks, workers, dispatch) {
        Ok(Some(h)) => {
            let ol = OLook::Split { m, p, pre, tail, nt, h };
            proof {
                assert(pre@ =~= c.okey@.subrange(0, p as int));
                assert(tail@ =~= c.okey@.subrange(p as int, no as int));
            }
            Ok(Some(ol))
        },
        Ok(None) => Ok(None),
        Err(e) => Err(e),
    }
}

// ------------------------------------------------------------------------------------------------ sorted runs

/// The most pieces of `orders_runs` (and the most descents that one range of its descent pass lists).
pub const MAX_RUNS: usize = 1024;

/// One sorted run of the orders: rows `s..s + m.no`, their keys `k` and the model over them.
#[derive(Clone, Copy)]
pub struct ORun {
    pub s: usize,
    pub k: &'static [i64],
    pub m: OModel,
}

pub open spec fn orun_ok(r: ORun, okey: Seq<i64>, p: int) -> bool {
    &&& r.s + r.m.no <= p && model_ok(r.m, r.k@) && r.k@ == okey.subrange(r.s as int, r.s + r.m.no)
}

pub open spec fn in_run(r: ORun, j: int) -> bool { r.s <= j < r.s + r.m.no }

pub open spec fn run_lt(rs: Seq<ORun>, i: int) -> bool { rs[i].m.kmax < rs[i + 1].m.kmin }

/// Some run holds row `j`.
pub open spec fn covered(rs: Seq<ORun>, j: int) -> bool { exists|i: int| 0 <= i < rs.len() && #[trigger] in_run(rs[i], j) }

/// Runs in key order with disjoint key ranges, each one exact, that hold every row of `0..p`.
pub open spec fn runs_ok(rs: Seq<ORun>, okey: Seq<i64>, p: int) -> bool {
    &&& forall|i: int| 0 <= i < rs.len() ==> #[trigger] orun_ok(rs[i], okey, p)
    &&& forall|i: int| 0 <= i && i + 1 < rs.len() ==> #[trigger] run_lt(rs, i)
    &&& forall|j: int| 0 <= j < p ==> #[trigger] covered(rs, j)
}

proof fn lemma_model_mm(m: OModel, k: Seq<i64>)
    requires model_ok(m, k),
    ensures m.kmin <= m.kmax,
{
    if m.no > 1 { assert(k[0] < k[m.no - 1]); }
}

proof fn lemma_runs_chain(rs: Seq<ORun>, okey: Seq<i64>, p: int, i: int, j: int)
    requires runs_ok(rs, okey, p), 0 <= i < j < rs.len(),
    ensures rs[i].m.kmax < rs[j].m.kmin,
    decreases j - i,
{
    assert(run_lt(rs, i));
    if i + 1 < j {
        assert(orun_ok(rs[i + 1], okey, p));
        lemma_model_mm(rs[i + 1].m, rs[i + 1].k@);
        lemma_runs_chain(rs, okey, p, i + 1, j);
    }
}

proof fn lemma_run_key(r: ORun, okey: Seq<i64>, p: int, j: int)
    requires orun_ok(r, okey, p), in_run(r, j), p <= okey.len(),
    ensures r.k@[j - r.s] == okey[j], r.m.kmin <= okey[j] <= r.m.kmax,
{
    let x = j - r.s;
    assert(r.k@[x] == okey[j]);
    if x > 0 { assert(r.k@[0] < r.k@[x]); }
    if x < r.m.no - 1 { assert(r.k@[x] < r.k@[r.m.no - 1]); }
}

/// No row of `0..p` holds `key` when the picked run (the last whose first key is not above `key`) does not.
proof fn lemma_runs_miss(rs: Seq<ORun>, okey: Seq<i64>, p: int, key: i64, pick: Option<usize>)
    requires
        runs_ok(rs, okey, p), p <= okey.len(),
        pick matches Some(i) ==> i < rs.len() && rs[i as int].m.kmin <= key && (i + 1 < rs.len() ==> key < rs[i + 1].m.kmin)
            && !has_key(rs[i as int].k@, key),
        pick is None ==> rs.len() == 0 || key < rs[0].m.kmin,
    ensures forall|j: int| 0 <= j < p ==> #[trigger] okey[j] != key,
{
    assert forall|j: int| 0 <= j < p implies #[trigger] okey[j] != key by {
        if okey[j] == key {
            assert(covered(rs, j));
            let i2 = choose|i2: int| 0 <= i2 < rs.len() && #[trigger] in_run(rs[i2], j);
            assert(orun_ok(rs[i2], okey, p));
            lemma_run_key(rs[i2], okey, p, j);
            match pick {
                None => {
                    if i2 > 0 {
                        assert(orun_ok(rs[0], okey, p));
                        lemma_model_mm(rs[0].m, rs[0].k@);
                        lemma_runs_chain(rs, okey, p, 0, i2);
                    }
                },
                Some(i) => {
                    let ii = i as int;
                    if i2 < ii {
                        lemma_runs_chain(rs, okey, p, i2, ii);
                    } else if i2 > ii {
                        if i2 > ii + 1 {
                            assert(orun_ok(rs[ii + 1], okey, p));
                            lemma_model_mm(rs[ii + 1].m, rs[ii + 1].k@);
                            lemma_runs_chain(rs, okey, p, ii + 1, i2);
                        }
                    } else {
                        assert(rs[ii].k@[j - rs[ii].s] == key);
                    }
                },
            }
        }
    }
}

/// The last run whose first key is not above `key`.
fn runs_pick(rs: &Vec<ORun>, key: i64) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < rs@.len() && rs@[i as int].m.kmin <= key && (i + 1 < rs@.len() ==> key < rs@[i + 1].m.kmin),
        r is None ==> rs@.len() == 0 || key < rs@[0].m.kmin,
    no_unwind
{
    let n = rs.len();
    if n == 0 || key < rs[0].m.kmin {
        return None;
    }
    let mut a: usize = 0;
    let mut b: usize = n;
    while b - a > 1
        invariant a < b <= n, n == rs@.len(), rs@[a as int].m.kmin <= key, b < n ==> key < rs@[b as int].m.kmin,
        decreases b - a,
    {
        let mid = a + (b - a) / 2;
        if rs[mid].m.kmin <= key { a = mid; } else { b = mid; }
    }
    Some(a)
}

/// The descents of rows `lo..hi` of the keys `k` (rows `i >= 1` whose key is not above the key of row `i - 1`):
/// the first `MAX_RUNS` of them, and their count (more than the list's length when the range has more; the pass then
/// stops). A hint only: `orders_runs` checks every run that it builds.
pub struct DescTask {
    pub k: &'static [i64],
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for DescTask {
    type Output = (Vec<usize>, usize);

    open spec fn pre(&self) -> bool { self.lo <= self.hi <= self.k@.len() }

    open spec fn post(&self, out: (Vec<usize>, usize)) -> bool { true }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<usize>, usize)) {
        let DescTask { k, lo, hi } = self;
        let mut v: Vec<usize> = Vec::new();
        let mut cnt: usize = 0;
        let mut full = false;
        let mut r: usize = if lo == 0 { 1 } else { lo };
        // stops at the first descent beyond `MAX_RUNS`: the count then only says that the list is cut
        while r < hi && !full
            invariant lo <= hi <= k@.len(), r >= 1, cnt <= r,
            decreases hi - r,
        {
            if k[r - 1] >= k[r] {
                if v.len() < MAX_RUNS { v.push(r); } else { full = true; }
                cnt = cnt + 1;
            }
            r = r + 1;
        }
        (v, cnt)
    }
}

/// The model's largest error over rows `lo..hi` of the run keys `k`, and whether the keys increase there (from row
/// `lo - 1` when `lo > 0`).
pub struct RunTask {
    pub k: &'static [i64],
    pub m: OModel,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for RunTask {
    type Output = (u64, bool);

    open spec fn pre(&self) -> bool {
        &&& self.lo <= self.hi <= self.k@.len() && 1 <= self.m.no && self.m.no == self.k@.len()
        &&& self.m.no < 0x100_0000_0000 && self.m.mul <= 0x1_0000_0000
    }

    open spec fn post(&self, out: (u64, bool)) -> bool {
        &&& out.0 < 0x100_0000_0000
        &&& forall|r: int| self.lo <= r < self.hi ==> mguess(self.m, #[trigger] self.k@[r] as int) - out.0 <= r <= mguess(self.m, self.k@[r] as int) + out.0
        &&& out.1 ==> forall|i: int| self.lo <= i < self.hi && i >= 1 ==> #[trigger] self.k@[i - 1] < self.k@[i]
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (u64, bool)) {
        let RunTask { k, m, lo, hi } = self;
        let mut err: u64 = 0;
        let mut inc = true;
        let mut r = lo;
        while r < hi
            invariant
                lo <= r <= hi <= k@.len(), 1 <= m.no == k@.len(), m.no < 0x100_0000_0000, err < 0x100_0000_0000,
                m.mul <= 0x1_0000_0000,
                forall|q: int| lo <= q < r ==> mguess(m, #[trigger] k@[q] as int) - err <= q <= mguess(m, k@[q] as int) + err,
                inc ==> forall|i: int| lo <= i < r && i >= 1 ==> #[trigger] k@[i - 1] < k@[i],
            decreases hi - r,
        {
            let x = k[r];
            if r > 0 && k[r - 1] >= x { inc = false; }
            let g = mguess_exec(&m, x);
            let e: u64 = if g >= r { (g - r) as u64 } else { (r - g) as u64 };
            if e > err { err = e; }
            r = r + 1;
        }
        (err, inc)
    }
}

/// Insert piece `x` (first key, first row, end row) into `pend`, kept in decreasing first-key order.
fn pend_insert(pend: &mut Vec<(i64, usize, usize)>, x: (i64, usize, usize))
    ensures final(pend)@.len() == old(pend)@.len() + 1,
{
    let mut a: usize = 0;
    let mut b: usize = pend.len();
    while a < b
        invariant a <= b <= pend@.len(),
        decreases b - a,
    {
        let mid = a + (b - a) / 2;
        if pend[mid].0 > x.0 { a = mid + 1; } else { b = mid; }
    }
    pend.insert(a, x);
}

/// Candidate pieces of `orders_runs` (a hint: every piece is checked when it is built). The runs between the
/// descents `bs`, from the first, without the runs shorter than 64 rows at the end (they and the rows after the last
/// listed descent are the rest), are cut where another piece's first key falls inside them, until no two pieces'
/// key ranges interleave (one sweep in first-key order: the open piece is cut at the next piece's first key and its
/// upper part goes back to the pending pieces). Returns the pieces' starts in row order and the end of the last
/// one; empty when the pieces would be more than `MAX_RUNS`.
fn runs_refine(k: &'static [i64], bs: &Vec<usize>) -> (r: Vec<usize>)
{
    let empty: Vec<usize> = Vec::new();
    let nb = bs.len();
    if nb < 2 {
        return empty;
    }
    let mut t = nb - 1;
    while t > 0
        invariant t < nb, nb == bs@.len(),
        decreases t,
    {
        let a = bs[t - 1];
        let e = bs[t];
        if e > a && e - a >= 64 { break; }
        t = t - 1;
    }
    if t == 0 || t > MAX_RUNS {
        return empty;
    }
    let mut pend: Vec<(i64, usize, usize)> = Vec::new();
    let mut q: usize = 0;
    while q < t
        invariant q <= t, t < nb, nb == bs@.len(), pend@.len() == q,
        decreases t - q,
    {
        let a = bs[q];
        let e = bs[q + 1];
        if !(a < e && e <= k.len()) {
            return empty;
        }
        pend_insert(&mut pend, (k[a], a, e));
        q = q + 1;
    }
    // the sweep: `out` holds the closed pieces, all below the open piece's first key
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut olo: usize = 0;
    let mut ohi: usize = 0;
    let mut has_open = false;
    let mut steps: usize = 0;
    while steps < 2 * MAX_RUNS + 2
        invariant out@.len() <= MAX_RUNS + 1, pend@.len() <= MAX_RUNS + 1,
        decreases 2 * MAX_RUNS + 2 - steps,
    {
        let x = match pend.pop() { Some(x) => x, None => { break; } };
        let (f, lo, hi) = x;
        if !(lo < hi && hi <= k.len()) {
            return empty;
        }
        if has_open {
            if !(olo < ohi && ohi <= k.len()) {
                return empty;
            }
            if k[ohi - 1] >= f {
                // cut the open piece at the first row whose key is above `f`
                let mut a: usize = olo;
                let mut b: usize = ohi;
                while a < b
                    invariant olo <= a <= b <= ohi, ohi <= k@.len(),
                    decreases b - a,
                {
                    let mid = a + (b - a) / 2;
                    if k[mid] > f { b = mid; } else { a = mid + 1; }
                }
                if a == olo {
                    return empty;
                }
                out.push((olo, a));
                if a < ohi {
                    if pend.len() > MAX_RUNS {
                        return empty;
                    }
                    pend_insert(&mut pend, (k[a], a, ohi));
                }
            } else {
                out.push((olo, ohi));
            }
        }
        olo = lo;
        ohi = hi;
        has_open = true;
        if out.len() + pend.len() > MAX_RUNS {
            return empty;
        }
        steps = steps + 1;
    }
    if pend.len() > 0 || !has_open {
        return empty;
    }
    out.push((olo, ohi));
    // the pieces in row order: their starts, then the last one's end
    let np = out.len();
    let mut ord: Vec<(usize, usize)> = Vec::new();
    let mut q: usize = 0;
    while q < np
        invariant q <= np, np == out@.len(),
        decreases np - q,
    {
        let x = out[q];
        let mut a: usize = 0;
        let mut b: usize = ord.len();
        while a < b
            invariant a <= b <= ord@.len(),
            decreases b - a,
        {
            let mid = a + (b - a) / 2;
            if ord[mid].0 < x.0 { a = mid + 1; } else { b = mid; }
        }
        ord.insert(a, x);
        q = q + 1;
    }
    let mut r: Vec<usize> = Vec::new();
    let mut q: usize = 0;
    while q < ord.len()
        decreases ord@.len() - q,
    {
        if q > 0 && ord[q - 1].1 != ord[q].0 {
            return empty;
        }
        r.push(ord[q].0);
        q = q + 1;
    }
    if ord.len() > 0 {
        r.push(ord[ord.len() - 1].1);
    }
    r
}

/// Run `x` in key order is run `ord[x]` in row order.
pub open spec fn perm_at(rs: Seq<ORun>, rs_row: Seq<ORun>, ord: Seq<usize>, t: int, x: int) -> bool {
    ord[x] < t && rs[x] == rs_row[ord[x] as int]
}

/// Candidate run `x` of `orders_runs`: rows `bs[x]..bs[x + 1]`, inside the runs' rows `0..b`, and its keys `sl[x]`.
pub open spec fn sl_ok(sl: Seq<&'static [i64]>, bs: Seq<usize>, okey: Seq<i64>, b: int, x: int) -> bool {
    bs[x] < bs[x + 1] <= b && sl[x]@ == okey.subrange(bs[x] as int, bs[x + 1] as int)
}

/// Orders written as sorted runs (key-range chunks loaded in another order), maybe followed by at most a quarter of
/// rows in any order: the runs cut into pieces with disjoint key ranges (`runs_refine`), a model per piece, found by
/// bisection over the pieces' first keys, and a hash index of the rest (`None` when the pieces would be more than
/// `MAX_RUNS`, a check fails or the rest is larger).
#[verifier::loop_isolation(false)]
pub fn orders_runs(c: &Cols, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Option<OLook>, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, c.no >= 1,
    ensures r matches Ok(Some(ol)) ==> olook_ok(ol, *c) && ol_full(ol),
{
    let no = c.no;
    if no as u64 >= 0x100_0000_0000u64 || no < 2 {
        return Ok(None);
    }
    assert(c.okey@.len() == no);
    let okey: &'static [i64] = c.okey;
    // 1. candidate run starts: the descents, in row order, up to the first range that has more than it lists
    let kd = { let w = no / 0x1_0000 + 1; if w < workers { w } else { workers } };
    let mut dtasks: Vec<DescTask> = Vec::new();
    let mut t: usize = 0;
    while t < kd
        invariant t <= kd, 1 <= kd <= MAX_WORKERS, dtasks@.len() == t, okey@.len() == no,
            forall|j: int| 0 <= j < t ==> (#[trigger] dtasks@[j]).pre(),
        decreases kd - t,
    {
        proof { lemma_split(no as int, kd as int, t as int, t + 1); lemma_split(no as int, kd as int, t + 1, kd as int); }
        let lo = split_exec(no, kd, t);
        let hi = split_exec(no, kd, t + 1);
        dtasks.push(DescTask { k: okey, lo, hi });
        t = t + 1;
    }
    let douts = match run_tasks(dtasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    let mut bs: Vec<usize> = Vec::new();
    bs.push(0);
    let mut complete = true;
    let mut j: usize = 0;
    while j < douts.len() && complete
        invariant bs@.len() >= 1, bs@.len() <= MAX_RUNS + 1,
        decreases douts@.len() - j,
    {
        let v: &Vec<usize> = &douts[j].0;
        let mut x: usize = 0;
        while x < v.len() && complete
            invariant bs@.len() >= 1, bs@.len() <= MAX_RUNS + 1,
            decreases v@.len() - x,
        {
            if bs.len() > MAX_RUNS { complete = false; } else { bs.push(v[x]); }
            x = x + 1;
        }
        if douts[j].1 != v.len() { complete = false; }
        j = j + 1;
    }
    if complete { bs.push(no); }
    // 2. pieces of the runs whose key ranges do not interleave; the rows after them are the rest
    let bs = runs_refine(okey, &bs);
    if bs.len() < 2 {
        return Ok(None);
    }
    let t = bs.len() - 1;
    let b = bs[t];
    if b > no || no - b > no / 4 || bs[0] != 0 {
        return Ok(None);
    }
    // 3. the runs' models: the error and the increase checked in one parallel pass
    let mut sl: Vec<&'static [i64]> = Vec::new();
    let mut m0s: Vec<OModel> = Vec::new();
    let mut tasks: Vec<RunTask> = Vec::new();
    let mut tq: Vec<usize> = Vec::new();
    let mut tlo: Vec<usize> = Vec::new();
    let mut thi: Vec<usize> = Vec::new();
    let mut q: usize = 0;
    while q < t
        invariant
            q <= t, t < bs@.len(), b == bs@[t as int], b <= no, okey@.len() == no, no < 0x100_0000_0000, 1 <= workers <= MAX_WORKERS,
            sl@.len() == q, m0s@.len() == q, tasks@.len() == tq@.len(), tasks@.len() == tlo@.len(), tasks@.len() == thi@.len(),
            forall|x: int| 0 <= x < q ==> #[trigger] sl_ok(sl@, bs@, okey@, b as int, x),
            forall|x: int| 0 <= x < q ==> (#[trigger] m0s@[x]).no == bs@[x + 1] - bs@[x] && 1 <= m0s@[x].no
                && m0s@[x].mul <= 0x1_0000_0000 && m0s@[x].kmin == sl@[x]@[0] && m0s@[x].kmax == sl@[x]@[m0s@[x].no - 1]
                && m0s@[x].err == 0,
            forall|y: int| 0 <= y < tasks@.len() ==> (#[trigger] tasks@[y]).pre() && tq@[y] < q && tasks@[y].k@ == sl@[tq@[y] as int]@
                && tasks@[y].m == m0s@[tq@[y] as int] && tasks@[y].lo == tlo@[y] && tasks@[y].hi == thi@[y],
        decreases t - q,
    {
        let a = bs[q];
        let e = bs[q + 1];
        if !(a < e && e <= b) {
            return Ok(None);
        }
        let (_, r1) = okey.split_at(a);
        let (s1, _) = r1.split_at(e - a);
        assert(s1@ =~= okey@.subrange(a as int, e as int));
        let n = e - a;
        let kmin = s1[0];
        let kmax = s1[n - 1];
        let range: u128 = if kmax >= kmin { (kmax as i128 - kmin as i128) as u128 + 1 } else { 1 };
        let mut mul: u128 = ((n as u128) * 0x1_0000_0000) / range;
        if mul > 0x1_0000_0000 { mul = 0x1_0000_0000; }
        let m0 = OModel { kmin, kmax, mul: mul as u64, err: 0, no: n };
        let kp = { let w = n / 0x1_0000 + 1; if w < workers { w } else { workers } };
        let mut x: usize = 0;
        while x < kp
            invariant
                x <= kp, 1 <= kp <= MAX_WORKERS, s1@.len() == n, 1 <= n < 0x100_0000_0000, m0.no == n, m0.mul <= 0x1_0000_0000,
                tasks@.len() == tq@.len(), tasks@.len() == tlo@.len(), tasks@.len() == thi@.len(), sl@.len() == q, m0s@.len() == q,
                forall|y: int| 0 <= y < tasks@.len() ==> (#[trigger] tasks@[y]).pre() && tq@[y] <= q
                    && (tq@[y] < q ==> tasks@[y].k@ == sl@[tq@[y] as int]@ && tasks@[y].m == m0s@[tq@[y] as int])
                    && (tq@[y] == q ==> tasks@[y].k@ == s1@ && tasks@[y].m == m0)
                    && tasks@[y].lo == tlo@[y] && tasks@[y].hi == thi@[y],
            decreases kp - x,
        {
            proof { lemma_split(n as int, kp as int, x as int, x + 1); lemma_split(n as int, kp as int, x + 1, kp as int); }
            let lo = split_exec(n, kp, x);
            let hi = split_exec(n, kp, x + 1);
            tasks.push(RunTask { k: s1, m: m0, lo, hi });
            tq.push(q);
            tlo.push(lo);
            thi.push(hi);
            x = x + 1;
        }
        let ghost sl0 = sl@;
        let ghost m00 = m0s@;
        sl.push(s1);
        m0s.push(m0);
        proof {
            assert forall|x: int| 0 <= x < q + 1 implies #[trigger] sl_ok(sl@, bs@, okey@, b as int, x) by {
                if x < q { assert(sl_ok(sl0, bs@, okey@, b as int, x)); assert(sl@[x] == sl0[x]); } else { assert(sl@[x] == s1); }
            }
            assert forall|x: int| 0 <= x < q + 1 implies (#[trigger] m0s@[x]).no == bs@[x + 1] - bs@[x] && 1 <= m0s@[x].no
                && m0s@[x].mul <= 0x1_0000_0000 && m0s@[x].kmin == sl@[x]@[0] && m0s@[x].kmax == sl@[x]@[m0s@[x].no - 1]
                && m0s@[x].err == 0 by {
                if x < q { assert(m0s@[x] == m00[x]); assert(sl@[x] == sl0[x]); } else { assert(m0s@[x] == m0); assert(sl@[x] == s1); }
            }
            assert forall|y: int| 0 <= y < tasks@.len() implies (#[trigger] tasks@[y]).pre() && tq@[y] < q + 1
                && tasks@[y].k@ == sl@[tq@[y] as int]@ && tasks@[y].m == m0s@[tq@[y] as int]
                && tasks@[y].lo == tlo@[y] && tasks@[y].hi == thi@[y] by {
                if tq@[y] < q {} else {}
            }
        }
        q = q + 1;
    }
    let ghost tv = tasks@;
    let ntk = tasks.len();
    let outs = match run_tasks(tasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    let mut rs_row: Vec<ORun> = Vec::new();
    let mut j: usize = 0;
    let mut q: usize = 0;
    while q < t
        invariant
            q <= t, t < bs@.len(), b == bs@[t as int], b <= no, okey@.len() == no, bs@[0] == 0, no < 0x100_0000_0000,
            sl@.len() == t, m0s@.len() == t, tv.len() == ntk, outs@.len() == ntk, tq@.len() == ntk, tlo@.len() == ntk, thi@.len() == ntk,
            j <= ntk,
            forall|x: int| 0 <= x < t ==> #[trigger] sl_ok(sl@, bs@, okey@, b as int, x),
            forall|x: int| 0 <= x < t ==> (#[trigger] m0s@[x]).no == bs@[x + 1] - bs@[x] && 1 <= m0s@[x].no
                && m0s@[x].mul <= 0x1_0000_0000 && m0s@[x].kmin == sl@[x]@[0] && m0s@[x].kmax == sl@[x]@[m0s@[x].no - 1]
                && m0s@[x].err == 0,
            forall|y: int| 0 <= y < ntk ==> (#[trigger] tv[y]).pre() && tq@[y] < t && tv[y].k@ == sl@[tq@[y] as int]@
                && tv[y].m == m0s@[tq@[y] as int] && tv[y].lo == tlo@[y] && tv[y].hi == thi@[y],
            forall|y: int| 0 <= y < ntk ==> #[trigger] tv[y].post(outs@[y]),
            rs_row@.len() == q,
            forall|x: int| 0 <= x < q ==> #[trigger] orun_ok(rs_row@[x], okey@, b as int) && rs_row@[x].s == bs@[x]
                && rs_row@[x].m.no == bs@[x + 1] - bs@[x],
            forall|jj: int| 0 <= jj < bs@[q as int] ==> #[trigger] covered(rs_row@, jj),
        decreases t - q,
    {
        let n = m0s[q].no;
        let s1 = sl[q];
        let m0 = m0s[q];
        proof { assert(sl_ok(sl@, bs@, okey@, b as int, q as int)); }
        let mut cur: usize = 0;
        let mut err: u64 = 0;
        while j < ntk && tq[j] == q
            invariant
                j <= ntk, cur <= n, n == m0.no, m0 == m0s@[q as int], s1@ == sl@[q as int]@, s1@.len() == n, err < 0x100_0000_0000,
                tv.len() == ntk, outs@.len() == ntk, tq@.len() == ntk, tlo@.len() == ntk, thi@.len() == ntk, q < t, sl@.len() == t, m0s@.len() == t,
                forall|y: int| 0 <= y < ntk ==> (#[trigger] tv[y]).pre() && tq@[y] < t && tv[y].k@ == sl@[tq@[y] as int]@
                    && tv[y].m == m0s@[tq@[y] as int] && tv[y].lo == tlo@[y] && tv[y].hi == thi@[y],
                forall|y: int| 0 <= y < ntk ==> #[trigger] tv[y].post(outs@[y]),
                forall|r: int| 0 <= r < cur ==> mguess(m0, #[trigger] s1@[r] as int) - err <= r <= mguess(m0, s1@[r] as int) + err,
                forall|i: int| 1 <= i < cur ==> #[trigger] s1@[i - 1] < s1@[i],
            decreases ntk - j,
        {
            proof { assert(tv[j as int].pre() && tv[j as int].post(outs@[j as int])); }
            if tlo[j] != cur {
                return Ok(None);
            }
            let (e, ok) = outs[j];
            if !ok {
                return Ok(None);
            }
            if e > err { err = e; }
            cur = thi[j];
            j = j + 1;
        }
        if cur != n {
            return Ok(None);
        }
        let m = OModel { kmin: m0.kmin, kmax: m0.kmax, mul: m0.mul, err, no: n };
        proof {
            lemma_adj_incr(s1@);
            assert forall|r: int| 0 <= r < m.no implies mguess(m, #[trigger] s1@[r] as int) - m.err <= r <= mguess(m, s1@[r] as int) + m.err by {
                assert(mguess(m, s1@[r] as int) == mguess(m0, s1@[r] as int));
            }
            assert(model_ok(m, s1@));
        }
        let ghost rs0 = rs_row@;
        rs_row.push(ORun { s: bs[q], k: s1, m });
        proof {
            assert(orun_ok(rs_row@[q as int], okey@, b as int));
            assert forall|x: int| 0 <= x < q + 1 implies #[trigger] orun_ok(rs_row@[x], okey@, b as int) && rs_row@[x].s == bs@[x]
                && rs_row@[x].m.no == bs@[x + 1] - bs@[x] by {
                if x < q { assert(rs_row@[x] == rs0[x]); }
            }
            assert forall|jj: int| 0 <= jj < bs@[q + 1] implies #[trigger] covered(rs_row@, jj) by {
                if jj < bs@[q as int] {
                    assert(covered(rs0, jj));
                    let x = choose|x: int| 0 <= x < q && #[trigger] in_run(rs0[x], jj);
                    assert(rs_row@[x] == rs0[x]);
                    assert(in_run(rs_row@[x], jj));
                } else {
                    assert(in_run(rs_row@[q as int], jj));
                }
            }
        }
        q = q + 1;
    }
    // 4. the runs in key order: sorted by first key, then checked (a permutation; each run's keys below the next's)
    let mut ord: Vec<usize> = Vec::new();
    let mut q: usize = 0;
    while q < t
        invariant rs_row@.len() == t,
        decreases t - q,
    {
        let kq = rs_row[q].m.kmin;
        let mut x = ord.len();
        while x > 0
            invariant x <= ord@.len(), rs_row@.len() == t,
            decreases x,
        {
            let o = ord[x - 1];
            if o >= t || rs_row[o].m.kmin <= kq { break; }
            x = x - 1;
        }
        ord.insert(x, q);
        q = q + 1;
    }
    if ord.len() != t {
        return Ok(None);
    }
    let mut seen: Vec<bool> = Vec::new();
    let mut q: usize = 0;
    while q < t
        invariant q <= t, seen@.len() == q, forall|y: int| 0 <= y < q ==> !seen@[y],
        decreases t - q,
    {
        seen.push(false);
        q = q + 1;
    }
    let mut rs: Vec<ORun> = Vec::new();
    let mut i: usize = 0;
    while i < t
        invariant
            i <= t, ord@.len() == t, seen@.len() == t, rs_row@.len() == t, rs@.len() == i,
            forall|x: int| 0 <= x < i ==> #[trigger] perm_at(rs@, rs_row@, ord@, t as int, x),
            forall|x: int| 0 <= x && x + 1 < i ==> #[trigger] run_lt(rs@, x),
            forall|y: int| 0 <= y < t && #[trigger] seen@[y] ==> exists|x: int| 0 <= x < i && ord@[x] == y,
        decreases t - i,
    {
        let o = ord[i];
        if o >= t || seen[o] {
            return Ok(None);
        }
        let ro = rs_row[o];
        if i > 0 && !(rs[i - 1].m.kmax < ro.m.kmin) {
            return Ok(None);
        }
        let ghost rs0 = rs@;
        let ghost seen0 = seen@;
        seen.set(o, true);
        rs.push(ro);
        proof {
            assert(ro == rs_row@[o as int]);
            assert(rs@[i as int] == ro);
            assert forall|x: int| 0 <= x && x + 1 < i + 1 implies #[trigger] run_lt(rs@, x) by {
                if x + 1 < i { assert(run_lt(rs0, x)); }
            }
            assert forall|x: int| 0 <= x < i + 1 implies #[trigger] perm_at(rs@, rs_row@, ord@, t as int, x) by {
                if x < i { assert(perm_at(rs0, rs_row@, ord@, t as int, x)); assert(rs@[x] == rs0[x]); }
                else { assert(x == i as int); assert(ord@[x] == o); }
            }
            assert forall|y: int| 0 <= y < t && #[trigger] seen@[y] implies exists|x: int| 0 <= x < i + 1 && ord@[x] == y by {
                if y != o as int {
                    assert(seen0[y]);
                    let x = choose|x: int| 0 <= x < i && ord@[x] == y;
                    assert(0 <= x < i + 1 && ord@[x] == y);
                } else {
                    assert(ord@[i as int] == y);
                }
            }
        }
        i = i + 1;
    }
    let mut q: usize = 0;
    while q < t
        invariant q <= t, seen@.len() == t, forall|y: int| 0 <= y < q ==> #[trigger] seen@[y],
        decreases t - q,
    {
        if !seen[q] {
            return Ok(None);
        }
        q = q + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < rs@.len() implies #[trigger] orun_ok(rs@[x], okey@, b as int) by {
            assert(perm_at(rs@, rs_row@, ord@, t as int, x));
            assert(orun_ok(rs_row@[ord@[x] as int], okey@, b as int));
        }
        assert forall|jj: int| 0 <= jj < b implies #[trigger] covered(rs@, jj) by {
            assert(covered(rs_row@, jj));
            let y = choose|y: int| 0 <= y < t && #[trigger] in_run(rs_row@[y], jj);
            assert(seen@[y]);
            let x = choose|x: int| 0 <= x < t && ord@[x] == y;
            assert(perm_at(rs@, rs_row@, ord@, t as int, x));
            assert(rs@[x] == rs_row@[y]);
            assert(in_run(rs@[x], jj));
        }
        assert(runs_ok(rs@, okey@, b as int));
    }
    // 5. the rest
    let (_, tail) = okey.split_at(b);
    let nt = no - b;
    proof { assert(tail@ =~= okey@.subrange(b as int, no as int)); }
    if nt == 0 {
        return Ok(Some(OLook::Runs { rs, p: b, tail, nt, h: None }));
    }
    let ks = KeySrc::Cols { k1: tail, k2: tail, n: nt };
    proof { assert(ks_wf(ks)); }
    match build(ks, workers, dispatch) {
        Ok(Some(h)) => Ok(Some(OLook::Runs { rs, p: b, tail, nt, h: Some(h) })),
        Ok(None) => Ok(None),
        Err(e) => Err(e),
    }
}

// ------------------------------------------------------------------------------------------------ years

/// Year offsets: `ylo + i` for `i < w`; `tab[d - dmin]` is the offset of day `d` (`dmin <= d <= dmax`).
pub struct YTab {
    pub dmin: i32,
    pub dmax: i32,
    pub ylo: i64,
    pub w: usize,
    pub tab: Vec<u32>,
}

pub open spec fn ytab2_ok(y: YTab) -> bool {
    &&& 1 <= y.w <= 0x100_0000 && y.dmin <= y.dmax
    &&& -0x1_0000_0000 < y.ylo < 0x1_0000_0000
    &&& y.tab@.len() == 0 || y.tab@.len() == y.dmax - y.dmin + 1
    &&& forall|i: int| 0 <= i < y.tab@.len() ==> #[trigger] y.tab@[i] < y.w && day_year((y.dmin + i) as i32) == y.ylo + y.tab@[i]
}

/// The year offset of day `d`, if inside the table's days.
pub fn year_off(y: &YTab, d: i32) -> (r: Option<usize>)
    requires ytab2_ok(*y),
    ensures r matches Some(i) ==> i < y.w && day_year(d) == y.ylo + i,
    no_unwind
{
    if d < y.dmin || d > y.dmax {
        return None;
    }
    if y.tab.len() == 0 {
        // no table (a long span): the year computed
        let yy = day_year_nu(d);
        if yy < y.ylo || yy - y.ylo >= y.w as i64 {
            return None;
        }
        return Some((yy - y.ylo) as usize);
    }
    let i = (d as i64 - y.dmin as i64) as usize;
    proof { assert((y.dmin + i) as i32 == d); }
    Some(y.tab[i] as usize)
}

/// The year table of the days `dmin..=dmax`; for more than `2^20` days no table is built and `year_off` computes
/// the year of each date. `None` when the years leave `-2^32 .. 2^32` or span `2^24` years or more.
pub fn year_tab(dmin: i32, dmax: i32) -> (r: Option<YTab>)
    requires dmin <= dmax,
    ensures r matches Some(y) ==> ytab2_ok(y) && y.dmin == dmin && y.dmax == dmax,
{
    let span = (dmax as i64 - dmin as i64) as u64 + 1;
    if span > 0x10_0000 {
        // a long span: no table; the years of the first and last day bound the years (a year outside them is not
        // placed, which sends the query to the general path)
        let y0 = day_year_exec(dmin);
        let y1 = day_year_exec(dmax);
        let ylo = if y0 < y1 { y0 } else { y1 };
        let yhi = if y0 < y1 { y1 } else { y0 };
        if ylo <= -0x1_0000_0000 || yhi >= 0x1_0000_0000 || yhi - ylo >= 0x100_0000 {
            return None;
        }
        return Some(YTab { dmin, dmax, ylo, w: (yhi - ylo + 1) as usize, tab: Vec::new() });
    }
    let n = span as usize;
    let mut years: Vec<i64> = Vec::new();
    let mut ylo: i64 = i64::MAX;
    let mut yhi: i64 = i64::MIN;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n as int == dmax - dmin + 1, years@.len() == i, n <= 0x40_0000,
            forall|x: int| 0 <= x < i ==> #[trigger] years@[x] as int == day_year((dmin + x) as i32) && ylo <= years@[x] <= yhi,
        decreases n - i,
    {
        let y = day_year_exec((dmin as i64 + i as i64) as i32);
        years.push(y);
        if y < ylo { ylo = y; }
        if y > yhi { yhi = y; }
        i = i + 1;
    }
    if ylo <= -0x1_0000_0000 || yhi >= 0x1_0000_0000 || yhi < ylo || yhi - ylo >= 0x100_0000 {
        return None;
    }
    let w = (yhi - ylo + 1) as usize;
    let mut tab: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n as int == dmax - dmin + 1, years@.len() == n, tab@.len() == i, 1 <= w <= 0x100_0000, w as int == yhi - ylo + 1,
            -0x1_0000_0000 < ylo <= yhi < 0x1_0000_0000,
            forall|x: int| 0 <= x < n ==> #[trigger] years@[x] as int == day_year((dmin + x) as i32) && ylo <= years@[x] <= yhi,
            forall|x: int| 0 <= x < i ==> #[trigger] tab@[x] < w && day_year((dmin + x) as i32) == ylo + tab@[x],
        decreases n - i,
    {
        tab.push((years[i] - ylo) as u32);
        i = i + 1;
    }
    Some(YTab { dmin, dmax, ylo, w, tab })
}

} // verus!
