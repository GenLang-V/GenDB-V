//! The counts of the selected suppliers over all lineitem rows (`supplier_counts`).
//!
//! 1. The selected suppliers (`build_sup`): the nations named `$1` (`text_is`), and the supplier rows whose nation key
//!    is one of theirs (by comparison with at most 16 keys, by a table over keys `0..NKEYS` when every nation key is
//!    small, else by an index of the keys; by a scan of the nations per supplier only if that index is incomplete),
//!    ascending (`SupMap::sel`), and their key lookup (`make_supmap`: a bitmap when the selected keys span a small
//!    range, with a direct map or a hashed key set behind it; else a hashed key set with a filter). No selected
//!    supplier: no count to compute.
//! 2. The lineitem rows are split into ranges that start at a change of `l_orderkey`: at most `SCAN_TASKS` (24: the
//!    scan is bound by memory, and more threads only contend), at most `workers`, at most one per `SCAN_MIN_ROWS`
//!    rows and at most about twice the rows per selected supplier; one `scan::ScanTask` per range (or the calling thread alone for one range).
//! 3. Each task records where `l_orderkey` goes down, and stops after too many such places. When no task stopped and
//!    the sorted segments between those places share no key (`segs_grouped`, else `merge::merge_grouped` within a
//!    budget), the rows of each key lie together (`runs::grouped`); the candidates whose order the gallop search
//!    missed (orders rows not in key order) are settled by one pass over orders (`defer`); every task's counts are
//!    then its range's counts. Otherwise the scans are discarded and the general path computes every count
//!    (`hashed::hashed_counts`; any row order).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::stores::StoresView;
use crate::link::query::{text_at, text_wf, TextView};
use crate::agent::cols::*;
use crate::agent::nf::*;
use crate::agent::runs::*;
use crate::agent::scan::*;
use crate::agent::common::zeroed::*;
use crate::agent::common::bits64::*;
use crate::agent::common::keymap::*;
use crate::agent::common::words::range_eq;
use crate::agent::hashed::{hashed_counts, split, bnd_ok};
use crate::agent::defer::*;
use crate::agent::merge::merge_grouped;
use crate::agent::agg::{parts_ok, csum, lemma_csum_push};

verus! {

/// Nation keys below this bound are counted in a table.
pub const NKEYS: usize = 1024;

// ------------------------------------------------------------------------------------------------ the parameter

/// Whether value `n` of a text column is the bytes `p` (`range_eq`: eight bytes per step).
pub fn text_is(off: &[i64], bytes: &[u8], n: usize, p: &[u8], Ghost(t): Ghost<TextView>, Ghost(rows): Ghost<int>) -> (r: bool)
    requires off@ == t.offsets, bytes@ == t.bytes, text_wf(t, rows), n < rows,
    ensures r == (text_at(t, n as int) == p@),
{
    let a = off[n];
    let b = off[n + 1];
    proof {
        assert(0 <= t.offsets[n as int] <= t.offsets[n + 1] <= t.bytes.len());
    }
    let blen = bytes.len();
    let len = (b - a) as usize;
    proof { assert(len as int == b - a && a as usize as int == a); }
    if len != p.len() {
        return false;
    }
    proof {
        assert(text_at(t, n as int) =~= bytes@.subrange(a as int, a + len));
        assert(p@ =~= p@.subrange(0, len as int));
    }
    range_eq(bytes, a as usize, p, 0, len)
}

// ------------------------------------------------------------------------------------------------ selected suppliers

/// `sel` lists exactly the supplier rows with a nation named `p`.
pub open spec fn sel_exact(m: SupMap, sv: StoresView, p: Seq<u8>) -> bool {
    &&& forall|ci: int| 0 <= ci < m.nsel ==> nw(sv, p, #[trigger] m.sel@[ci] as int) > 0
    &&& forall|s: int| 0 <= s < n_s(sv) && nw(sv, p, s) > 0 ==> exists|ci: int| 0 <= ci < m.nsel && #[trigger] m.sel@[ci] == s
}

/// The nations of the rows `[lo, hi)` (`nat_ok`): per row whether its name is `p` (`nm`), the keys of those named `p`
/// (`mk`), whether every key of the range is below `NKEYS` (`small`), and then per small key the number of the
/// range's nations named `p` with it (`tab`).
pub struct NatOut {
    pub nm: Vec<bool>,
    pub mk: Vec<i64>,
    pub small: bool,
    pub tab: Vec<u64>,
}

pub open spec fn nat_ok(sv: StoresView, p: Seq<u8>, lo: int, hi: int, o: NatOut) -> bool {
    nat_parts_ok(sv, p, lo, hi, o.nm@, o.mk@, o.small, o.tab@)
}

pub open spec fn nat_parts_ok(sv: StoresView, p: Seq<u8>, lo: int, hi: int, nm: Seq<bool>, mk: Seq<i64>, small: bool,
    tab: Seq<u64>) -> bool {
    &&& nm.len() == hi - lo
    &&& forall|n: int| 0 <= n < hi - lo ==> #[trigger] nm[n] == (nname(sv, lo + n) == p)
    &&& forall|i: int| 0 <= i < mk.len() ==> #[trigger] key_named(sv, p, mk[i])
    &&& forall|n: int| lo <= n < hi && nname(sv, n) == p ==> exists|i: int| 0 <= i < mk.len() && #[trigger] mk[i] == nkey(sv)[n]
    &&& tab.len() == NKEYS
    &&& forall|v: int| 0 <= v < NKEYS ==> #[trigger] tab[v] <= hi - lo
    &&& small ==> forall|v: int| 0 <= v < NKEYS ==> #[trigger] tab[v] as int == ncnt(sv, p, v, hi) - ncnt(sv, p, v, lo)
    &&& small ==> forall|n: int| lo <= n < hi ==> 0 <= #[trigger] nkey(sv)[n] < NKEYS
}

/// The nations of the rows `[lo, hi)`, in one pass.
fn nation_range(c: &Cols, p: &[u8], lo: usize, hi: usize, Ghost(sv): Ghost<StoresView>) -> (o: NatOut)
    requires cols_ok(*c, sv), lo <= hi <= c.nn,
    ensures nat_ok(sv, p@, lo as int, hi as int, o),
{
    let ghost pb = p@;
    let mut nm: Vec<bool> = Vec::new();
    let mut mk: Vec<i64> = Vec::new();
    let mut tab = zeros_u64(NKEYS);
    let mut small = true;
    let mut n: usize = lo;
    while n < hi
        invariant
            cols_ok(*c, sv), lo <= n <= hi, hi <= c.nn, pb == p@,
            nm@.len() == n - lo,
            forall|k: int| 0 <= k < n - lo ==> #[trigger] nm@[k] == (nname(sv, lo + k) == pb),
            forall|i: int| 0 <= i < mk@.len() ==> #[trigger] key_named(sv, pb, mk@[i]),
            forall|x: int| lo <= x < n && nname(sv, x) == pb ==> exists|i: int| 0 <= i < mk@.len() && #[trigger] mk@[i] == nkey(sv)[x],
            tab@.len() == NKEYS,
            forall|v: int| 0 <= v < NKEYS ==> #[trigger] tab@[v] <= n - lo,
            small ==> forall|v: int| 0 <= v < NKEYS ==> #[trigger] tab@[v] as int == ncnt(sv, pb, v, n as int) - ncnt(sv, pb, v, lo as int),
            small ==> forall|x: int| lo <= x < n ==> 0 <= #[trigger] nkey(sv)[x] < NKEYS,
        decreases hi - n,
    {
        let b = text_is(c.nnoff, c.nnb, n, p, Ghost(nname_col(sv)), Ghost(n_n(sv)));
        let k = c.nkey[n];
        let ghost (nm0, mk0, tab0) = (nm@, mk@, tab@);
        nm.push(b);
        if b {
            mk.push(k);
            proof { assert(nhit(sv, pb, mk@[mk0.len() as int] as int, n as int)); }
        }
        if k >= 0 && k < NKEYS as i64 {
            if b {
                let ku = k as usize;
                tab.set(ku, tab[ku] + 1);
            }
        } else {
            small = false;
        }
        proof {
            assert forall|x: int| 0 <= x < n + 1 - lo implies #[trigger] nm@[x] == (nname(sv, lo + x) == pb) by {
                if x < n - lo { assert(nm@[x] == nm0[x]); }
            }
            assert forall|i: int| 0 <= i < mk@.len() implies #[trigger] key_named(sv, pb, mk@[i]) by {
                if i < mk0.len() { assert(mk@[i] == mk0[i]); assert(key_named(sv, pb, mk0[i])); }
            }
            assert forall|x: int| lo <= x < n + 1 && nname(sv, x) == pb implies exists|i: int| 0 <= i < mk@.len() && #[trigger] mk@[i] == nkey(sv)[x] by {
                if x < n {
                    let i = choose|i: int| 0 <= i < mk0.len() && #[trigger] mk0[i] == nkey(sv)[x];
                    assert(mk@[i] == nkey(sv)[x]);
                } else {
                    assert(mk@[mk0.len() as int] == nkey(sv)[x]);
                }
            }
            assert forall|v: int| 0 <= v < NKEYS implies #[trigger] tab@[v] <= n + 1 - lo by {
                assert(tab0[v] <= n - lo);
            }
            if small {
                assert forall|v: int| 0 <= v < NKEYS implies #[trigger] tab@[v] as int
                    == ncnt(sv, pb, v, n + 1) - ncnt(sv, pb, v, lo as int) by {
                    assert(ncnt(sv, pb, v, n + 1) == ncnt(sv, pb, v, n as int) + if nhit(sv, pb, v, n as int) { 1nat } else { 0nat });
                }
            }
        }
        n = n + 1;
    }
    let o = NatOut { nm, mk, small, tab };
    proof {
        assert(o.nm@.len() == hi - lo);
        assert(forall|k: int| 0 <= k < hi - lo ==> #[trigger] o.nm@[k] == (nname(sv, lo + k) == pb));
        assert(forall|v: int| 0 <= v < NKEYS ==> #[trigger] o.tab@[v] <= hi - lo);
        assert(forall|i: int| 0 <= i < o.mk@.len() ==> #[trigger] key_named(sv, pb, o.mk@[i]));
        assert forall|x: int| lo <= x < hi && nname(sv, x) == pb implies exists|i: int| 0 <= i < o.mk@.len() && #[trigger] o.mk@[i] == nkey(sv)[x] by {
            assert(lo <= x < n && nname(sv, x) == pb);
            let i = choose|i: int| 0 <= i < mk@.len() && #[trigger] mk@[i] == nkey(sv)[x];
            assert(o.mk@[i] == nkey(sv)[x]);
        }
        assert(o.tab@.len() == NKEYS);
        assert(o.small ==> forall|v: int| 0 <= v < NKEYS ==> #[trigger] o.tab@[v] as int == ncnt(sv, pb, v, hi as int) - ncnt(sv, pb, v, lo as int));
        assert(o.small ==> forall|x: int| lo <= x < hi ==> 0 <= #[trigger] nkey(sv)[x] < NKEYS);
    }
    o
}

pub struct NatTask {
    pub c: Cols,
    pub p: Arc<Vec<u8>>,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for NatTask {
    type Output = NatOut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& self.lo <= self.hi <= self.c.nn
    }

    open spec fn post(&self, out: NatOut) -> bool {
        nat_ok(self.sv@, self.p@, self.lo as int, self.hi as int, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: NatOut) {
        let NatTask { c, p, lo, hi, sv } = self;
        let pv: &Vec<u8> = &*p;
        nation_range(&c, pv.as_slice(), lo, hi, sv)
    }
}

/// Nation rows per task, at least.
pub const NAT_ROWS: usize = 16384;

/// The nations of all rows: one pass over ranges of nation rows (in parallel tasks for a large nation table), the
/// ranges' results joined in range order.
fn nation_all(c: &Cols, p: &[u8], workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<NatOut, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(o) ==> nat_ok(sv, p@, 0, c.nn as int, o),
{
    let ghost pb = p@;
    let want = c.nn / NAT_ROWS;
    let nt: usize = if want < workers { want } else { workers };
    if nt <= 1 {
        return Ok(nation_range(c, p, 0, c.nn, Ghost(sv)));
    }
    let b = split(c.nn, nt);
    let mut pv: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < p.len()
        invariant i <= p@.len(), pv@ == p@.subrange(0, i as int),
        decreases p@.len() - i,
    {
        pv.push(p[i]);
        proof { assert(pv@ =~= p@.subrange(0, i + 1)); }
        i = i + 1;
    }
    proof { assert(pv@ =~= p@); }
    let pa = Arc::new(pv);
    let mut tasks: Vec<NatTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv), bnd_ok(b@, nt as int, c.nn as int), t <= nt, tasks@.len() == t, pa@ == pb,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && tasks@[u].lo == b@[u] && tasks@[u].hi == b@[u + 1]
                && tasks@[u].sv@ == sv && tasks@[u].p@ == pb,
        decreases nt - t,
    {
        proof { assert(b@[t as int] <= b@[t + 1]); }
        tasks.push(NatTask { c: *c, p: pa.clone(), lo: b[t], hi: b[t + 1], sv: Ghost(sv) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let mut outs = match fork_join(dispatch, tasks) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ghost ov = outs@;
    proof {
        assert forall|u: int| 0 <= u < nt implies nat_ok(sv, pb, b@[u] as int, b@[u + 1] as int, #[trigger] ov[u]) by {
            assert(tv[u].post(ov[u]));
        }
    }
    // the ranges in order
    let mut nm: Vec<bool> = Vec::new();
    let mut mk: Vec<i64> = Vec::new();
    let mut tab = zeros_u64(NKEYS);
    let mut small = true;
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv), bnd_ok(b@, nt as int, c.nn as int), t <= nt, ov.len() == nt, outs@ == ov.subrange(t as int, nt as int),
            forall|u: int| 0 <= u < nt ==> nat_ok(sv, pb, b@[u] as int, b@[u + 1] as int, #[trigger] ov[u]),
            nat_parts_ok(sv, pb, 0, b@[t as int] as int, nm@, mk@, small, tab@),
        decreases nt - t,
    {
        proof { assert(b@[t as int] <= b@[t + 1]); }
        let ghost (nm0, mk0, tab0) = (nm@, mk@, tab@);
        let ghost lo = b@[t as int] as int;
        let ghost hi = b@[t + 1] as int;
        proof {
            assert forall|i: int| 0 <= i < mk0.len() implies #[trigger] key_named(sv, pb, mk0[i]) by {
                assert(key_named(sv, pb, mk@[i]));
            }
        }
        let o = outs.remove(0);
        proof {
            assert(o == ov[t as int]);
            assert(outs@ =~= ov.subrange(t + 1, nt as int));
        }
        let NatOut { nm: mut onm, mk: mut omk, small: osm, tab: otab } = o;
        let ghost (onm0, omk0) = (onm@, omk@);
        nm.append(&mut onm);
        mk.append(&mut omk);
        let mut v: usize = 0;
        while v < NKEYS
            invariant
                v <= NKEYS, tab@.len() == NKEYS, otab@.len() == NKEYS, tab0.len() == NKEYS, 0 <= lo <= hi,
                forall|w: int| 0 <= w < NKEYS ==> #[trigger] tab0[w] <= lo,
                forall|w: int| 0 <= w < NKEYS ==> #[trigger] otab@[w] <= hi - lo,
                hi <= usize::MAX,
                forall|w: int| 0 <= w < v ==> #[trigger] tab@[w] == tab0[w] + otab@[w],
                forall|w: int| v <= w < NKEYS ==> #[trigger] tab@[w] == tab0[w],
            decreases NKEYS - v,
        {
            proof { assert(tab@[v as int] == tab0[v as int]); assert(tab0[v as int] + otab@[v as int] <= hi); }
            let x = tab[v] + otab[v];
            tab.set(v, x);
            v = v + 1;
        }
        let ghost sm0 = small;
        small = small && osm;
        proof {
            let oo = ov[t as int];
            assert(nat_parts_ok(sv, pb, lo, hi, oo.nm@, oo.mk@, oo.small, oo.tab@));
            assert(oo.nm@ == onm0 && oo.mk@ == omk0 && oo.tab@ == otab@ && oo.small == osm);
            assert(nm@ == nm0 + onm0);
            assert(mk@ == mk0 + omk0);
            assert forall|n: int| 0 <= n < hi implies #[trigger] nm@[n] == (nname(sv, 0 + n) == pb) by {
                if n >= lo { assert(nm@[n] == onm0[n - lo]); assert(lo + (n - lo) == n); } else { assert(nm@[n] == nm0[n]); }
            }
            assert forall|i: int| 0 <= i < mk@.len() implies #[trigger] key_named(sv, pb, mk@[i]) by {
                if i < mk0.len() {
                    assert(mk@[i] == mk0[i]);
                    assert(key_named(sv, pb, mk0[i]));
                } else {
                    assert(mk@[i] == omk0[i - mk0.len()]);
                    assert(key_named(sv, pb, oo.mk@[i - mk0.len()]));
                }
            }
            assert forall|x: int| 0 <= x < hi && nname(sv, x) == pb implies exists|i: int| 0 <= i < mk@.len() && #[trigger] mk@[i] == nkey(sv)[x] by {
                if x < lo {
                    let i = choose|i: int| 0 <= i < mk0.len() && #[trigger] mk0[i] == nkey(sv)[x];
                    assert(mk@[i] == nkey(sv)[x]);
                } else {
                    assert(lo <= x < hi && nname(sv, x) == pb);
                    assert(exists|i: int| 0 <= i < oo.mk@.len() && #[trigger] oo.mk@[i] == nkey(sv)[x]);
                    let i = choose|i: int| 0 <= i < oo.mk@.len() && #[trigger] oo.mk@[i] == nkey(sv)[x];
                    assert(mk@[mk0.len() + i] == nkey(sv)[x]);
                }
            }
            assert forall|v: int| 0 <= v < NKEYS implies #[trigger] tab@[v] <= hi - 0 by {}
            if small {
                assert(sm0 && osm);
                assert forall|v: int| 0 <= v < NKEYS implies #[trigger] tab@[v] as int == ncnt(sv, pb, v, hi) - ncnt(sv, pb, v, 0) by {
                    assert(tab0[v] as int == ncnt(sv, pb, v, lo) - ncnt(sv, pb, v, 0));
                    assert(otab@[v] as int == ncnt(sv, pb, v, hi) - ncnt(sv, pb, v, lo));
                }
                assert forall|x: int| 0 <= x < hi implies 0 <= #[trigger] nkey(sv)[x] < NKEYS by {
                    if x >= lo { assert(oo.small); }
                }
            }
            assert(nat_parts_ok(sv, pb, 0, hi, nm@, mk@, small, tab@));
        }
        t = t + 1;
    }
    Ok(NatOut { nm, mk, small, tab })
}

/// The number of nations named `p` with key `v`, by a scan of the nations.
fn ncount(c: &Cols, nm: &Vec<bool>, v: i64, Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>) -> (w: u64)
    requires cols_ok(*c, sv), nm@.len() == c.nn, forall|n: int| 0 <= n < c.nn ==> #[trigger] nm@[n] == (nname(sv, n) == p),
    ensures w as int == ncnt(sv, p, v as int, n_n(sv)),
{
    let mut w: u64 = 0;
    let mut n: usize = 0;
    while n < c.nn
        invariant cols_ok(*c, sv), nm@.len() == c.nn, forall|k: int| 0 <= k < c.nn ==> #[trigger] nm@[k] == (nname(sv, k) == p),
            n <= c.nn, w as int == ncnt(sv, p, v as int, n as int), w <= n,
        decreases c.nn - n,
    {
        if nm[n] && c.nkey[n] == v {
            w = w + 1;
        }
        n = n + 1;
    }
    w
}

/// A nation named `p` has key `k`.
pub open spec fn key_named(sv: StoresView, p: Seq<u8>, k: i64) -> bool {
    exists|n: int| 0 <= n < n_n(sv) && #[trigger] nhit(sv, p, k as int, n)
}

/// `mk` lists the keys of the nations named `p`.
pub open spec fn mk_ok(sv: StoresView, p: Seq<u8>, mk: Seq<i64>) -> bool {
    &&& forall|i: int| 0 <= i < mk.len() ==> #[trigger] key_named(sv, p, mk[i])
    &&& forall|n: int| 0 <= n < n_n(sv) && nname(sv, n) == p ==> exists|i: int| 0 <= i < mk.len() && #[trigger] mk[i] == nkey(sv)[n]
}

/// Whether `k` is one of the keys `mk`.
fn in_keys(mk: &Vec<i64>, k: i64) -> (r: bool)
    ensures r == exists|i: int| 0 <= i < mk@.len() && #[trigger] mk@[i] == k,
{
    let mut i: usize = 0;
    while i < mk.len()
        invariant i <= mk@.len(), forall|j: int| 0 <= j < i ==> #[trigger] mk@[j] != k,
        decreases mk@.len() - i,
    {
        if mk[i] == k {
            return true;
        }
        i = i + 1;
    }
    false
}

/// A nation named `p` with key `v` makes the count positive.
proof fn lemma_ncnt_pos(sv: StoresView, p: Seq<u8>, v: int, n: int, m: int)
    requires 0 <= n < m <= n_n(sv), nhit(sv, p, v, n),
    ensures ncnt(sv, p, v, m) >= 1,
    decreases m,
{
    if m - 1 > n { lemma_ncnt_pos(sv, p, v, n, m - 1); }
}

/// A listed key: the count is positive.
proof fn lemma_mk_in(sv: StoresView, p: Seq<u8>, mk: Seq<i64>, k: i64)
    requires mk_ok(sv, p, mk), exists|i: int| 0 <= i < mk.len() && #[trigger] mk[i] == k,
    ensures ncnt(sv, p, k as int, n_n(sv)) > 0,
{
    let i = choose|i: int| 0 <= i < mk.len() && #[trigger] mk[i] == k;
    assert(key_named(sv, p, mk[i]));
    let n = choose|n: int| 0 <= n < n_n(sv) && #[trigger] nhit(sv, p, mk[i] as int, n);
    lemma_ncnt_pos(sv, p, k as int, n, n_n(sv));
}

/// A key not listed: the count is 0.
proof fn lemma_mk_out(sv: StoresView, p: Seq<u8>, mk: Seq<i64>, k: i64)
    requires sv_facts(sv), mk_ok(sv, p, mk), !(exists|i: int| 0 <= i < mk.len() && #[trigger] mk[i] == k),
    ensures ncnt(sv, p, k as int, n_n(sv)) == 0,
{
    assert forall|n: int| 0 <= n < n_n(sv) implies !#[trigger] nhit(sv, p, k as int, n) by {
        if nhit(sv, p, k as int, n) {
            let i = choose|i: int| 0 <= i < mk.len() && #[trigger] mk[i] == nkey(sv)[n];
        }
    }
    lemma_ncnt_le1(sv, p, k as int, n_n(sv));
}

/// What the supplier selection knows about the nations named `p`: per nation whether it has that name (`nm`), their
/// keys (`mk`), and the lookup of a supplier's nation key that applies: a comparison with each key (`few`: at most
/// 16), a count per key (`small`: every nation key below `NKEYS`), an index of the keys (`indexed`), else a scan of
/// the nations.
pub struct NSel {
    pub nm: Vec<bool>,
    pub mk: Vec<i64>,
    pub few: bool,
    pub small: bool,
    pub tab: Vec<u64>,
    pub indexed: bool,
    pub nkm: KeyMap,
    pub nkv: Vec<usize>,
    pub mku: Vec<u64>,
}

/// The facts of `NSel` for the name `pb`.
pub open spec fn nsel_ok(c: Cols, ns: NSel, sv: StoresView, pb: Seq<u8>) -> bool {
    &&& cols_ok(c, sv)
    &&& ns.nm@.len() == c.nn
    &&& forall|n: int| 0 <= n < c.nn ==> #[trigger] ns.nm@[n] == (nname(sv, n) == pb)
    &&& mk_ok(sv, pb, ns.mk@)
    &&& ns.few == (ns.mk@.len() <= 16)
    &&& ns.tab@.len() == NKEYS
    &&& km_ok(ns.nkm)
    &&& ns.nkv@.len() == ns.nkm.nslots
    &&& ns.indexed ==> ns.mku@.len() == ns.mk@.len() && forall|j: int| 0 <= j < ns.mk@.len() ==> #[trigger] ns.mku@[j] == ns.mk@[j] as u64
    &&& ns.indexed ==> forall|x: int| 0 <= x < ns.nkm.nslots && #[trigger] occ(ns.nkm, x)
            ==> ns.nkv@[x] < ns.mku@.len() && ns.mku@[ns.nkv@[x] as int] == ns.nkm.keys@[x]
    &&& ns.indexed ==> forall|j: int| 0 <= j < ns.mku@.len() ==> km_has(ns.nkm, #[trigger] ns.mku@[j])
    &&& ns.small ==> forall|v: int| 0 <= v < NKEYS ==> #[trigger] ns.tab@[v] as int == ncnt(sv, pb, v, n_n(sv))
    &&& ns.small ==> forall|n: int| 0 <= n < n_n(sv) ==> 0 <= #[trigger] nkey(sv)[n] < NKEYS
}

/// Whether supplier row `s` is selected: some nation named `p` has its nation key.
fn selected(c: &Cols, ns: &NSel, s: usize, Ghost(sv): Ghost<StoresView>, Ghost(pb): Ghost<Seq<u8>>) -> (r: bool)
    requires nsel_ok(*c, *ns, sv, pb), s < c.ns,
    ensures r == (nw(sv, pb, s as int) > 0),
{
    let k = c.snk[s];
    let w: u64 = if ns.few {
        if in_keys(&ns.mk, k) {
            proof { lemma_mk_in(sv, pb, ns.mk@, k); }
            1
        } else {
            proof { lemma_mk_out(sv, pb, ns.mk@, k); }
            0
        }
    } else if ns.small {
        if k >= 0 && k < NKEYS as i64 {
            ns.tab[k as usize]
        } else {
            proof {
                assert forall|n: int| 0 <= n < n_n(sv) implies !#[trigger] nhit(sv, pb, k as int, n) by {}
                lemma_ncnt_le1(sv, pb, k as int, n_n(sv));
            }
            0
        }
    } else if ns.indexed {
        match find(&ns.nkm, k as u64) {
            Some(x) => {
                proof {
                    let j = ns.nkv@[x as int] as int;
                    assert(occ(ns.nkm, x as int));
                    assert(ns.mku@[j] == ns.mk@[j] as u64);
                    lemma_u64_key(ns.mk@[j], k);
                    assert(ns.mk@[j] == k);
                    lemma_mk_in(sv, pb, ns.mk@, k);
                }
                1
            },
            None => {
                proof {
                    if exists|i: int| 0 <= i < ns.mk@.len() && #[trigger] ns.mk@[i] == k {
                        let i = choose|i: int| 0 <= i < ns.mk@.len() && #[trigger] ns.mk@[i] == k;
                        assert(km_has(ns.nkm, ns.mku@[i]));
                        assert(ns.mku@[i] == k as u64);
                    }
                    lemma_mk_out(sv, pb, ns.mk@, k);
                }
                0
            },
        }
    } else {
        ncount(c, &ns.nm, k, Ghost(sv), Ghost(pb))
    };
    w > 0
}

/// The selected supplier rows of `[lo, hi)`, ascending.
pub open spec fn part_sel_ok(sv: StoresView, pb: Seq<u8>, lo: int, hi: int, sel: Seq<usize>) -> bool {
    &&& forall|ci: int| 0 <= ci < sel.len() ==> lo <= #[trigger] sel[ci] < hi
    &&& forall|x: int, y: int| 0 <= x < y < sel.len() ==> #[trigger] sel[x] < #[trigger] sel[y]
    &&& forall|ci: int| 0 <= ci < sel.len() ==> nw(sv, pb, #[trigger] sel[ci] as int) > 0
    &&& forall|t: int| lo <= t < hi && nw(sv, pb, t) > 0 ==> exists|ci: int| 0 <= ci < sel.len() && #[trigger] sel[ci] == t
}

/// The selected supplier rows of `[lo, hi)`.
fn select_range(c: &Cols, ns: &NSel, lo: usize, hi: usize, Ghost(sv): Ghost<StoresView>, Ghost(pb): Ghost<Seq<u8>>)
    -> (o: SelOut)
    requires nsel_ok(*c, *ns, sv, pb), lo <= hi <= c.ns,
    ensures part_sel_ok(sv, pb, lo as int, hi as int, o.sel@), keys_of(sv, o.sel@, o.keys@),
{
    let mut sel: Vec<usize> = Vec::new();
    let mut keys: Vec<i64> = Vec::new();
    let mut s: usize = lo;
    while s < hi
        invariant
            nsel_ok(*c, *ns, sv, pb), lo <= s <= hi, hi <= c.ns,
            part_sel_ok(sv, pb, lo as int, s as int, sel@), keys_of(sv, sel@, keys@),
        decreases hi - s,
    {
        let ghost sel0 = sel@;
        let ghost keys0 = keys@;
        if selected(c, ns, s, Ghost(sv), Ghost(pb)) {
            sel.push(s);
            keys.push(c.skey[s]);
            proof {
                assert forall|x: int, y: int| 0 <= x < y < sel@.len() implies #[trigger] sel@[x] < #[trigger] sel@[y] by {
                    if y < sel0.len() { assert(sel0[x] < sel0[y]); } else { assert(lo <= sel0[x] < s); }
                }
                assert forall|ci: int| 0 <= ci < sel@.len() implies nw(sv, pb, #[trigger] sel@[ci] as int) > 0 by {
                    if ci < sel0.len() { assert(sel@[ci] == sel0[ci]); }
                }
                assert forall|ci: int| 0 <= ci < sel@.len() implies lo <= #[trigger] sel@[ci] < s + 1 by {
                    if ci < sel0.len() { assert(sel@[ci] == sel0[ci]); }
                }
                assert forall|ci: int| 0 <= ci < keys@.len() implies #[trigger] keys@[ci] == skey(sv)[sel@[ci] as int] by {
                    if ci < keys0.len() { assert(keys@[ci] == keys0[ci] && sel@[ci] == sel0[ci]); }
                }
            }
        }
        proof {
            assert forall|t: int| lo <= t < s + 1 && nw(sv, pb, t) > 0 implies exists|ci: int| 0 <= ci < sel@.len() && #[trigger] sel@[ci] == t by {
                if t < s {
                    let ci = choose|ci: int| 0 <= ci < sel0.len() && #[trigger] sel0[ci] == t;
                    assert(sel@[ci] == t);
                } else {
                    assert(sel@[sel0.len() as int] == t);
                }
            }
        }
        s = s + 1;
    }
    SelOut { sel, keys }
}

/// The selected supplier rows of a range with their keys.
pub struct SelOut {
    pub sel: Vec<usize>,
    pub keys: Vec<i64>,
}

/// `keys` holds the key of each supplier row of `sel`.
pub open spec fn keys_of(sv: StoresView, sel: Seq<usize>, keys: Seq<i64>) -> bool {
    &&& keys.len() == sel.len()
    &&& forall|ci: int| 0 <= ci < keys.len() ==> #[trigger] keys[ci] == skey(sv)[sel[ci] as int]
}

/// One selection task: the supplier rows `[lo, hi)`.
pub struct SelTask {
    pub c: Cols,
    pub ns: Arc<NSel>,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
    pub pb: Ghost<Seq<u8>>,
}

impl WorkerTask for SelTask {
    type Output = SelOut;

    open spec fn pre(&self) -> bool {
        &&& nsel_ok(self.c, *self.ns, self.sv@, self.pb@)
        &&& self.lo <= self.hi <= self.c.ns
    }

    open spec fn post(&self, out: SelOut) -> bool {
        part_sel_ok(self.sv@, self.pb@, self.lo as int, self.hi as int, out.sel@) && keys_of(self.sv@, out.sel@, out.keys@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: SelOut) {
        let SelTask { c, ns, lo, hi, sv, pb } = self;
        select_range(&c, &*ns, lo, hi, sv, pb)
    }
}

/// The selected supplier rows, ascending: one task per range of `SEL_ROWS` suppliers or more (at most `workers`
/// tasks); a small table on the calling thread.
fn select_all(c: &Cols, nsa: &Arc<NSel>, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(pb): Ghost<Seq<u8>>) -> (r: Result<SelOut, WorkerFailure>)
    requires nsel_ok(*c, **nsa, sv, pb), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(o) ==> part_sel_ok(sv, pb, 0, c.ns as int, o.sel@) && keys_of(sv, o.sel@, o.keys@),
{
    let want = c.ns / SEL_ROWS;
    let nt: usize = if want < workers { want } else { workers };
    if nt <= 1 {
        return Ok(select_range(c, &**nsa, 0, c.ns, Ghost(sv), Ghost(pb)));
    }
    let b = split(c.ns, nt);
    let mut tasks: Vec<SelTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            nsel_ok(*c, **nsa, sv, pb), bnd_ok(b@, nt as int, c.ns as int), t <= nt, tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && tasks@[u].lo == b@[u] && tasks@[u].hi == b@[u + 1]
                && tasks@[u].sv@ == sv && tasks@[u].pb@ == pb,
        decreases nt - t,
    {
        proof { assert(b@[t as int] <= b@[t + 1]); }
        let ghost tk0 = tasks@;
        tasks.push(SelTask { c: *c, ns: nsa.clone(), lo: b[t], hi: b[t + 1], sv: Ghost(sv), pb: Ghost(pb) });
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies (#[trigger] tasks@[u]).pre() && tasks@[u].lo == b@[u]
                && tasks@[u].hi == b@[u + 1] && tasks@[u].sv@ == sv && tasks@[u].pb@ == pb by {
                if u < t { assert(tasks@[u] == tk0[u]); }
            }
        }
        t = t + 1;
    }
    let ghost tv = tasks@;
    let mut outs = match fork_join(dispatch, tasks) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ghost ov = outs@;
    // the parts in range order, each moved onto the end
    let mut sel: Vec<usize> = Vec::new();
    let mut keys: Vec<i64> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            bnd_ok(b@, nt as int, c.ns as int), ov.len() == nt, tv.len() == nt, t <= nt, outs@ == ov.subrange(t as int, nt as int),
            forall|u: int| 0 <= u < nt ==> (#[trigger] tv[u]).lo == b@[u] && tv[u].hi == b@[u + 1] && tv[u].sv@ == sv && tv[u].pb@ == pb,
            forall|u: int| 0 <= u < nt ==> #[trigger] tv[u].post(ov[u]),
            part_sel_ok(sv, pb, 0, b@[t as int] as int, sel@), keys_of(sv, sel@, keys@),
        decreases nt - t,
    {
        proof {
            assert(tv[t as int].post(ov[t as int]));
            assert(b@[t as int] <= b@[t + 1]);
        }
        let ghost s0 = sel@;
        let ghost lo = b@[t as int] as int;
        let ghost hi = b@[t + 1] as int;
        let ghost k0 = keys@;
        let o = outs.remove(0);
        proof {
            assert(o == ov[t as int]);
            assert(outs@ =~= ov.subrange(t + 1, nt as int));
        }
        let SelOut { sel: mut part, keys: mut pk } = o;
        let ghost pt = part@;
        let ghost pkv = pk@;
        sel.append(&mut part);
        keys.append(&mut pk);
        proof {
            assert(part_sel_ok(sv, pb, lo, hi, pt));
            assert(keys_of(sv, pt, pkv));
            assert(keys@ == k0 + pkv);
            assert forall|ci: int| 0 <= ci < keys@.len() implies #[trigger] keys@[ci] == skey(sv)[sel@[ci] as int] by {
                if ci < k0.len() {
                    assert(keys@[ci] == k0[ci] && sel@[ci] == s0[ci]);
                } else {
                    assert(keys@[ci] == pkv[ci - k0.len()] && sel@[ci] == pt[ci - s0.len()]);
                }
            }
            assert(sel@ == s0 + pt);
            assert forall|ci: int| 0 <= ci < sel@.len() implies 0 <= #[trigger] sel@[ci] < hi by {
                if ci >= s0.len() { assert(sel@[ci] == pt[ci - s0.len()]); } else { assert(sel@[ci] == s0[ci]); }
            }
            assert forall|x1: int, y1: int| 0 <= x1 < y1 < sel@.len() implies #[trigger] sel@[x1] < #[trigger] sel@[y1] by {
                if y1 < s0.len() {
                    assert(sel@[x1] == s0[x1] && sel@[y1] == s0[y1]);
                } else if x1 < s0.len() {
                    assert(sel@[x1] == s0[x1] && sel@[y1] == pt[y1 - s0.len()]);
                    assert(s0[x1] < lo);
                } else {
                    assert(sel@[x1] == pt[x1 - s0.len()] && sel@[y1] == pt[y1 - s0.len()]);
                }
            }
            assert forall|ci: int| 0 <= ci < sel@.len() implies nw(sv, pb, #[trigger] sel@[ci] as int) > 0 by {
                if ci >= s0.len() { assert(sel@[ci] == pt[ci - s0.len()]); } else { assert(sel@[ci] == s0[ci]); }
            }
            assert forall|u: int| 0 <= u < hi && nw(sv, pb, u) > 0 implies exists|ci: int| 0 <= ci < sel@.len() && #[trigger] sel@[ci] == u by {
                if u < lo {
                    let ci = choose|ci: int| 0 <= ci < s0.len() && #[trigger] s0[ci] == u;
                    assert(sel@[ci] == u);
                } else {
                    let y = choose|y: int| 0 <= y < pt.len() && #[trigger] pt[y] == u;
                    assert(sel@[s0.len() + y] == u);
                }
            }
        }
        t = t + 1;
    }
    Ok(SelOut { sel, keys })
}

/// Supplier rows per selection task, at least.
pub const SEL_ROWS: usize = 8192;

/// The selected suppliers and the scan's key lookup.
pub fn build_sup(c: &Cols, p: &[u8], workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<SupMap, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(m) ==> sup_ok(m, sv) && sel_exact(m, sv, p@) && m.skey == c.skey,
{
    let ghost pb = p@;
    let no = match nation_all(c, p, workers, dispatch, Ghost(sv)) { Ok(o) => o, Err(e) => return Err(e) };
    let NatOut { nm, mk, small, tab } = no;
    proof {
        assert forall|n: int| 0 <= n < c.nn implies #[trigger] nm@[n] == (nname(sv, n) == pb) by {
            assert(nm@[n] == (nname(sv, 0 + n) == pb));
        }
        assert(mk_ok(sv, pb, mk@));
        if small {
            assert forall|v: int| 0 <= v < NKEYS implies #[trigger] tab@[v] as int == ncnt(sv, pb, v, n_n(sv)) by {
                assert(ncnt(sv, pb, v, 0) == 0);
            }
        }
    }
    // a few nations named `$1` (usually one): compare each supplier's nation key with their keys; more, with keys
    // beyond the table: look the key up in an index of their keys
    let few = mk.len() <= 16;
    let mut mku: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < mk.len() && !few && !small
        invariant i <= mk@.len(), mku@.len() == i, forall|j: int| 0 <= j < i ==> #[trigger] mku@[j] == mk@[j] as u64,
        decreases mk@.len() - i,
    {
        mku.push(mk[i] as u64);
        i = i + 1;
    }
    let (nkm, nkv, indexed) = key_index(&mku);
    let indexed = indexed && mku.len() == mk.len();
    let none = mk.len() == 0;
    let ns = NSel { nm, mk, few, small, tab, indexed, nkm, nkv, mku };
    let nsa = Arc::new(ns);
    let so: SelOut = if none {
        SelOut { sel: Vec::new(), keys: Vec::new() }
    } else {
        match select_all(c, &nsa, workers, dispatch, Ghost(sv), Ghost(pb)) {
            Ok(v) => v,
            Err(e) => return Err(e),
        }
    };
    let SelOut { sel, keys } = so;
    proof {
        if none {
            assert forall|t: int| 0 <= t < c.ns implies nw(sv, pb, t) == 0 by { lemma_mk_out(sv, pb, nsa.mk@, snk(sv)[t]); }
        }
        assert(sel_ok(sel@, c.ns as int));
    }
    let m = make_supmap(c, sel, &keys, Ghost(sv));
    proof {
        assert(m.sel@ == sel@);
    }
    Ok(m)
}

/// The key of selected supplier `ci` in the list `sel`.
pub open spec fn skc(sv: StoresView, sel: Seq<usize>, ci: int) -> i64 { skey(sv)[sel[ci] as int] }

/// The smallest and the largest key of the selected suppliers (a nonempty list).
fn key_range(c: &Cols, sel: &Vec<usize>, keys: &Vec<i64>, Ghost(sv): Ghost<StoresView>) -> (r: (i64, i64))
    requires cols_ok(*c, sv), sel_ok(sel@, c.ns as int), keys_of(sv, sel@, keys@), sel@.len() > 0,
    ensures forall|ci: int| 0 <= ci < sel@.len() ==> r.0 <= #[trigger] skc(sv, sel@, ci) <= r.1,
{
    let mut lo: i64 = keys[0];
    let mut hi: i64 = lo;
    let mut ci: usize = 1;
    while ci < sel.len()
        invariant
            cols_ok(*c, sv), sel_ok(sel@, c.ns as int), keys_of(sv, sel@, keys@), 1 <= ci <= sel@.len(),
            forall|d: int| 0 <= d < ci ==> lo <= #[trigger] skc(sv, sel@, d) <= hi,
        decreases sel@.len() - ci,
    {
        let k = keys[ci];
        if k < lo { lo = k; }
        if k > hi { hi = k; }
        ci = ci + 1;
    }
    (lo, hi)
}

/// The bitmap of the selected keys over `[base, base + rng)`: bit `k - base` set for every selected key `k`.
fn key_bitmap(c: &Cols, sel: &Vec<usize>, keys: &Vec<i64>, base: i64, rng: usize, Ghost(sv): Ghost<StoresView>) -> (nb: Vec<u64>)
    requires
        cols_ok(*c, sv), sel_ok(sel@, c.ns as int), keys_of(sv, sel@, keys@),
        forall|ci: int| 0 <= ci < sel@.len() ==> 0 <= #[trigger] skc(sv, sel@, ci) - base < rng,
    ensures
        nb@.len() == rng / 64 + 1,
        forall|ci: int| 0 <= ci < sel@.len() ==> #[trigger] nbit(nb@, skc(sv, sel@, ci) - base),
{
    let nsel = sel.len();
    let mut nb = zeros_u64(rng / 64 + 1);
    let mut ci: usize = 0;
    while ci < nsel
        invariant
            cols_ok(*c, sv), sel_ok(sel@, c.ns as int), keys_of(sv, sel@, keys@), nsel == sel@.len(), ci <= nsel,
            forall|cj: int| 0 <= cj < sel@.len() ==> 0 <= #[trigger] skc(sv, sel@, cj) - base < rng,
            nb@.len() == rng / 64 + 1,
            forall|cj: int| 0 <= cj < ci ==> #[trigger] nbit(nb@, skc(sv, sel@, cj) - base),
        decreases nsel - ci,
    {
        let ghost nb0 = nb@;
        let k = keys[ci];
        proof { assert(0 <= skc(sv, sel@, ci as int) - base < rng); }
        let d = (k as i128 - base as i128) as usize;
        proof {
            assert(d / 64 < rng / 64 + 1) by (nonlinear_arith) requires d < rng;
        }
        let wd = nb[d / 64];
        let t: u64 = (d % 64) as u64;
        nb.set(d / 64, wd | (1u64 << t));
        proof {
            assert forall|cj: int| 0 <= cj < ci + 1 implies #[trigger] nbit(nb@, skc(sv, sel@, cj) - base) by {
                let x = skc(sv, sel@, cj) - base;
                assert(0 <= x < rng);
                let u = (x % 64) as u64;
                if x / 64 == d / 64 {
                    lemma_bit_or(wd, 1, t, u);
                    assert(nb@[x / 64] == wd | (1u64 << t));
                    assert(wd == nb0[x / 64]);
                    if cj < ci {
                        assert(nbit(nb0, x));
                        assert(bit(nb0[x / 64], u));
                    } else {
                        assert(x == d as int);
                        assert(u == t);
                    }
                    assert(bit(nb@[x / 64], u));
                } else {
                    assert(nb@[x / 64] == nb0[x / 64]);
                    if cj < ci { assert(nbit(nb0, x)); } else { assert(x == d as int); }
                }
            }
        }
        ci = ci + 1;
    }
    nb
}

/// The direct map of the selected keys over `[base, base + rng)`: `cmap[k - base]` is `ci + 1` for the key `k` of
/// selected supplier `ci`, 0 elsewhere.
fn direct_map(c: &Cols, sel: &Vec<usize>, keys: &Vec<i64>, base: i64, rng: usize, Ghost(sv): Ghost<StoresView>) -> (cmap: Vec<u32>)
    requires
        cols_ok(*c, sv), sel_ok(sel@, c.ns as int), keys_of(sv, sel@, keys@), sel@.len() < u32::MAX,
        forall|ci: int| 0 <= ci < sel@.len() ==> 0 <= #[trigger] skc(sv, sel@, ci) - base < rng,
    ensures
        cmap@.len() == rng,
        forall|d: int| 0 <= d < rng && #[trigger] cmap@[d] != 0 ==> cmap@[d] - 1 < sel@.len() && skc(sv, sel@, cmap@[d] - 1) == base + d,
        forall|ci: int| 0 <= ci < sel@.len() ==> cmap@[#[trigger] skc(sv, sel@, ci) - base] != 0,
{
    let nsel = sel.len();
    let mut cmap = zeros_u32(rng);
    let mut ci: usize = 0;
    while ci < nsel
        invariant
            cols_ok(*c, sv), sel_ok(sel@, c.ns as int), keys_of(sv, sel@, keys@), nsel == sel@.len(), nsel < u32::MAX, ci <= nsel,
            forall|cj: int| 0 <= cj < sel@.len() ==> 0 <= #[trigger] skc(sv, sel@, cj) - base < rng,
            cmap@.len() == rng,
            forall|d: int| 0 <= d < rng && #[trigger] cmap@[d] != 0 ==> cmap@[d] - 1 < ci && skc(sv, sel@, cmap@[d] - 1) == base + d,
            forall|cj: int| 0 <= cj < ci ==> cmap@[#[trigger] skc(sv, sel@, cj) - base] != 0,
        decreases nsel - ci,
    {
        let ghost cm0 = cmap@;
        let k = keys[ci];
        proof { assert(0 <= skc(sv, sel@, ci as int) - base < rng); }
        let d = (k as i128 - base as i128) as usize;
        cmap.set(d, (ci + 1) as u32);
        proof {
            assert forall|x: int| 0 <= x < rng && #[trigger] cmap@[x] != 0 implies cmap@[x] - 1 < ci + 1
                && skc(sv, sel@, cmap@[x] - 1) == base + x by {
                if x != d as int { assert(cmap@[x] == cm0[x]); }
            }
            assert forall|cj: int| 0 <= cj < ci + 1 implies cmap@[#[trigger] skc(sv, sel@, cj) - base] != 0 by {
                let x = skc(sv, sel@, cj) - base;
                if x != d as int { assert(cmap@[x] == cm0[x]); }
            }
        }
        ci = ci + 1;
    }
    cmap
}

/// The hashed map of the selected keys (`keymap::key_set`): per slot of `km` the compact index `kv[slot]` of its key;
/// with `r.2` every slot's index is right and every selected key is in `km` (both checked).
fn hashed_map(c: &Cols, sel: &Vec<usize>, keys: &Vec<i64>, Ghost(sv): Ghost<StoresView>) -> (r: (KeyMap, Vec<u32>, bool))
    requires cols_ok(*c, sv), sel_ok(sel@, c.ns as int), keys_of(sv, sel@, keys@), sel@.len() < u32::MAX,
    ensures
        km_ok(r.0), r.1@.len() == r.0.nslots,
        r.2 ==> forall|s: int| 0 <= s < r.0.nslots && #[trigger] occ(r.0, s)
            ==> r.1@[s] < sel@.len() && skc(sv, sel@, r.1@[s] as int) as u64 == r.0.keys@[s],
        r.2 ==> forall|ci: int| 0 <= ci < sel@.len() ==> km_has(r.0, #[trigger] skc(sv, sel@, ci) as u64),
{
    let nsel = sel.len();
    let mut ks: Vec<u64> = Vec::new();
    let mut ci: usize = 0;
    while ci < nsel
        invariant cols_ok(*c, sv), sel_ok(sel@, c.ns as int), keys_of(sv, sel@, keys@), nsel == sel@.len(), ci <= nsel,
        decreases nsel - ci,
    {
        ks.push(keys[ci] as u64);
        ci = ci + 1;
    }
    let km = key_set(&ks);
    proof { lemma_km_sizes(km); }
    let mut kv = zeros_u32(km.nslots);
    let mut all = true;
    // every selected key's slot gets its index
    let mut ci: usize = 0;
    while ci < nsel
        invariant
            cols_ok(*c, sv), sel_ok(sel@, c.ns as int), keys_of(sv, sel@, keys@), nsel == sel@.len(), nsel < u32::MAX, ci <= nsel,
            km_ok(km), kv@.len() == km.nslots,
            all ==> forall|cj: int| 0 <= cj < ci ==> km_has(km, #[trigger] skc(sv, sel@, cj) as u64),
        decreases nsel - ci,
    {
        let k = keys[ci] as u64;
        match find(&km, k) {
            Some(s) => {
                kv.set(s, ci as u32);
                proof {
                    if all {
                        assert forall|cj: int| 0 <= cj < ci + 1 implies km_has(km, #[trigger] skc(sv, sel@, cj) as u64) by {
                            if cj == ci as int { assert(occ(km, s as int) && km.keys@[s as int] == k); }
                        }
                    }
                }
            },
            None => {
                all = false;
            },
        }
        ci = ci + 1;
    }
    // every occupied slot's index has the slot's key
    let n = km.nslots;
    let mut s: usize = 0;
    while s < n && all
        invariant
            cols_ok(*c, sv), sel_ok(sel@, c.ns as int), keys_of(sv, sel@, keys@), nsel == sel@.len(), s <= n, n == km.nslots,
            km_ok(km), kv@.len() == n, km.keys@.len() == n,
            all ==> forall|cj: int| 0 <= cj < nsel ==> km_has(km, #[trigger] skc(sv, sel@, cj) as u64),
            all ==> forall|x: int| 0 <= x < s && #[trigger] occ(km, x)
                ==> kv@[x] < nsel && skc(sv, sel@, kv@[x] as int) as u64 == km.keys@[x],
        decreases n - s,
    {
        if is_occ(&km, s) {
            let ci = kv[s] as usize;
            if !(ci < nsel && keys[ci] as u64 == km.keys[s]) {
                all = false;
            }
        }
        s = s + 1;
    }
    (km, kv, all)
}

/// The selected suppliers' map. When the selected keys span at most `4 * ns + 1024` values: a bitmap over the span
/// (the scan's filter), and the lookup by a direct map when the span is at most `16 * nsel + 4096` values (zeroing a
/// map much wider than the selected suppliers would cost more than hashing them), else by a key set. Otherwise only
/// the key set (and a scan of `sel` only when the key set overflows, which its slack makes unlikely).
fn make_supmap(c: &Cols, sel: Vec<usize>, keys: &Vec<i64>, Ghost(sv): Ghost<StoresView>) -> (m: SupMap)
    requires cols_ok(*c, sv), sel_ok(sel@, c.ns as int), keys_of(sv, sel@, keys@),
    ensures sup_ok(m, sv), m.sel@ == sel@, m.skey == c.skey,
{
    let nsel = sel.len();
    let tab = low_bit_table();
    if nsel > 0 && nsel < u32::MAX as usize {
        let (lo, hi) = key_range(c, &sel, keys, Ghost(sv));
        let span: i128 = hi as i128 - lo as i128 + 1;
        if span <= 4 * c.ns as i128 + 1024 && span <= usize::MAX as i128 {
            let rng = span as usize;
            proof {
                assert forall|ci: int| 0 <= ci < sel@.len() implies 0 <= #[trigger] skc(sv, sel@, ci) - lo < rng by {
                    assert(lo <= skc(sv, sel@, ci) <= hi);
                }
            }
            let nb = key_bitmap(c, &sel, keys, lo, rng, Ghost(sv));
            let direct = span <= 16 * nsel as i128 + 4096;
            let cmap: Vec<u32> = if direct { direct_map(c, &sel, keys, lo, rng, Ghost(sv)) } else { Vec::new() };
            let (km, kv, all) = if direct {
                let km0 = new_map(0);
                proof { lemma_km_sizes(km0); }
                let kv0 = zeros_u32(km0.nslots);
                (km0, kv0, false)
            } else {
                hashed_map(c, &sel, keys, Ghost(sv))
            };
            // the bitmap is the scan's filter: no key filter
            let kf = KeyFilter { bits: zeros_u64(1), fmask: 0 };
            let m = SupMap { dense: true, direct, hashed: all, cmap, nb, rng, base: lo, km, kv, kf, tab, sel,
                skey: c.skey, ns: c.ns, nsel };
            proof {
                reveal(bitmap_ok);
                assert forall|ci: int| 0 <= ci < nsel implies #[trigger] ckey(m, ci) == skc(sv, sel@, ci) as int by {}
                assert forall|ci: int| 0 <= ci < m.nsel implies 0 <= #[trigger] ckey(m, ci) - m.base < m.rng
                    && nbit(m.nb@, ckey(m, ci) - m.base) by {
                    assert(ckey(m, ci) == skc(sv, sel@, ci) as int);
                    assert(nbit(nb@, skc(sv, sel@, ci) - lo));
                }
                if direct {
                    assert forall|d: int| 0 <= d < m.rng && #[trigger] m.cmap@[d] != 0
                        implies m.cmap@[d] - 1 < m.nsel && ckey(m, m.cmap@[d] - 1) == m.base + d by {
                        assert(ckey(m, m.cmap@[d] - 1) == skc(sv, sel@, m.cmap@[d] - 1) as int);
                    }
                    assert forall|ci: int| 0 <= ci < m.nsel implies 0 <= #[trigger] ckey(m, ci) - m.base < m.rng
                        && m.cmap@[ckey(m, ci) - m.base] != 0 by {
                        assert(ckey(m, ci) == skc(sv, sel@, ci) as int);
                    }
                }
                if all {
                    assert forall|x: int| 0 <= x < m.km.nslots && #[trigger] occ(m.km, x)
                        implies m.kv@[x] < m.nsel && ckey64(m, m.kv@[x] as int) as u64 == m.km.keys@[x] by {
                        assert(ckey64(m, m.kv@[x] as int) == skc(sv, sel@, m.kv@[x] as int));
                    }
                    assert forall|ci: int| 0 <= ci < m.nsel implies km_has(m.km, #[trigger] ckey64(m, ci) as u64) by {
                        assert(ckey64(m, ci) == skc(sv, sel@, ci));
                    }
                }
            }
            return m;
        }
    }
    let (km, kv, all) = if nsel < u32::MAX as usize {
        hashed_map(c, &sel, keys, Ghost(sv))
    } else {
        let km0 = new_map(0);
        proof { lemma_km_sizes(km0); }
        let kv0 = zeros_u32(km0.nslots);
        proof {
            assert forall|s: int| 0 <= s < km0.nslots implies !#[trigger] occ(km0, s) by {
                if occ(km0, s) { assert(km_has(km0, km0.keys@[s])); }
            }
        }
        (km0, kv0, false)
    };
    let kf = filter_of(&km, nsel);
    let m = SupMap { dense: false, direct: false, hashed: all, cmap: Vec::new(), nb: Vec::new(), rng: 0, base: 0, km, kv, kf, tab,
        sel, skey: c.skey, ns: c.ns, nsel };
    proof {
        assert forall|ci: int| 0 <= ci < nsel implies #[trigger] ckey64(m, ci) == skc(sv, sel@, ci) by {}
        if all {
            assert forall|x: int| 0 <= x < m.km.nslots && #[trigger] occ(m.km, x)
                implies m.kv@[x] < m.nsel && ckey64(m, m.kv@[x] as int) as u64 == m.km.keys@[x] by {
                assert(ckey64(m, m.kv@[x] as int) == skc(sv, sel@, m.kv@[x] as int));
            }
            assert forall|ci: int| 0 <= ci < m.nsel implies km_has(m.km, #[trigger] ckey64(m, ci) as u64) by {
                assert(ckey64(m, ci) == skc(sv, sel@, ci));
            }
        }
    }
    m
}

// ------------------------------------------------------------------------------------------------ the general path

/// The EXISTS and the NOT EXISTS's subquery of lineitem row `i`, by a scan of every row. Called only by the count
/// pass of `hashed` for a candidate row whose order key is in no key set (see `hashed`, step 5).
pub fn others(c: &Cols, i: usize, Ghost(sv): Ghost<StoresView>) -> (r: (bool, bool))
    requires cols_ok(*c, sv), i < c.nl,
    ensures r.0 == ex2(sv, i as int), r.1 == ex3(sv, i as int),
{
    let mut e2 = false;
    let mut e3 = false;
    let mut j: usize = 0;
    while j < c.nl
        invariant
            cols_ok(*c, sv), i < c.nl, j <= c.nl,
            e2 == exists|t: int| 0 <= t < j && #[trigger] other_at(sv, i as int, t),
            e3 == exists|t: int| 0 <= t < j && #[trigger] other_at(sv, i as int, t) && late(sv, t),
        decreases c.nl - j,
    {
        if c.lk[j] == c.lk[i] && c.ls[j] != c.ls[i] {
            proof { assert(other_at(sv, i as int, j as int)); }
            e2 = true;
            if c.lr[j] > c.lc[j] {
                e3 = true;
            }
        }
        j = j + 1;
    }
    (e2, e3)
}

// ------------------------------------------------------------------------------------------------ the parallel path

/// The range bounds: ascending from 0 to `nl`, every inner bound at a key change.
pub open spec fn bounds_ok(sv: StoresView, lb: Seq<usize>, nt: int) -> bool {
    &&& lb.len() == nt + 1
    &&& lb[0] == 0
    &&& lb[nt] == n_l(sv)
    &&& forall|t: int| 0 <= t < nt ==> lb[t] <= #[trigger] lb[t + 1]
    &&& forall|t: int| 0 <= t <= nt ==> #[trigger] lb[t] <= n_l(sv)
    &&& forall|t: int| 0 <= t <= nt ==> (lb[t] == 0 || lb[t] == n_l(sv) || lk(sv)[lb[t] - 1] != lk(sv)[#[trigger] lb[t] as int])
}

/// `nt` ranges of about equal size starting at key changes.
fn make_bounds(c: &Cols, nt: usize, Ghost(sv): Ghost<StoresView>) -> (lb: Vec<usize>)
    requires cols_ok(*c, sv), 1 <= nt <= MAX_WORKERS,
    ensures bounds_ok(sv, lb@, nt as int),
{
    let nl = c.nl;
    let chunk = nl / nt;
    let mut lb: Vec<usize> = Vec::new();
    lb.push(0);
    let mut t: usize = 1;
    while t < nt
        invariant
            cols_ok(*c, sv), nl == c.nl, chunk == nl / nt, 1 <= nt <= MAX_WORKERS, 1 <= t <= nt, lb@.len() == t, lb@[0] == 0,
            forall|u: int| 0 <= u < t - 1 ==> lb@[u] <= #[trigger] lb@[u + 1],
            forall|u: int| 0 <= u < t ==> #[trigger] lb@[u] <= nl,
            forall|u: int| 0 <= u < t ==> (lb@[u] == 0 || lb@[u] == nl || lk(sv)[lb@[u] - 1] != lk(sv)[#[trigger] lb@[u] as int]),
        decreases nt - t,
    {
        let prev = lb[t - 1];
        let mut b: usize = if chunk <= nl / t {
            proof {
                assert(t * chunk <= t * (nl / t)) by (nonlinear_arith) requires 1 <= t, chunk <= nl / t;
                assert(t * (nl / t) <= nl) by (nonlinear_arith) requires 1 <= t;
            }
            t * chunk
        } else {
            nl
        };
        if b < prev {
            b = prev;
        }
        while b > 0 && b < nl && c.lk[b] == c.lk[b - 1]
            invariant cols_ok(*c, sv), nl == c.nl, prev <= b <= nl,
            decreases nl - b,
        {
            b = b + 1;
        }
        let ghost lb0 = lb@;
        lb.push(b);
        proof {
            assert forall|u: int| 0 <= u < t implies lb@[u] <= #[trigger] lb@[u + 1] by {
                if u < t - 1 { assert(lb@[u] == lb0[u] && lb@[u + 1] == lb0[u + 1]); }
            }
            assert forall|u: int| 0 <= u < t + 1 implies (lb@[u] == 0 || lb@[u] == nl || lk(sv)[lb@[u] - 1] != lk(sv)[#[trigger] lb@[u] as int]) by {
                if u < t { assert(lb@[u] == lb0[u]); }
            }
        }
        t = t + 1;
    }
    let ghost lb0 = lb@;
    lb.push(nl);
    proof {
        assert forall|u: int| 0 <= u < nt implies lb@[u] <= #[trigger] lb@[u + 1] by {
            if u < nt - 1 { assert(lb@[u] == lb0[u] && lb@[u + 1] == lb0[u + 1]); }
        }
        assert forall|u: int| 0 <= u <= nt implies (lb@[u] == 0 || lb@[u] == nl || lk(sv)[lb@[u] - 1] != lk(sv)[#[trigger] lb@[u] as int]) by {
            if u < nt { assert(lb@[u] == lb0[u]); }
        }
    }
    lb
}

/// The task facts the merge needs, per range `t`.
pub open spec fn task_ok(tk: ScanTask, c: Cols, m: SupMap, sv: StoresView, lb: Seq<usize>, t: int) -> bool {
    &&& tk.c == c
    &&& *tk.m == m
    &&& tk.lo == lb[t]
    &&& tk.hi == lb[t + 1]
    &&& tk.sv@ == sv
    &&& tk.pre()
}

/// One task per range.
fn make_tasks(c: &Cols, m: &Arc<SupMap>, lb: &Vec<usize>, nt: usize, Ghost(sv): Ghost<StoresView>) -> (tasks: Vec<ScanTask>)
    requires cols_ok(*c, sv), sup_ok(**m, sv), bounds_ok(sv, lb@, nt as int), 1 <= nt <= MAX_WORKERS, m.nsel < usize::MAX - 1,
    ensures tasks@.len() == nt, forall|t: int| 0 <= t < nt ==> task_ok(#[trigger] tasks@[t], *c, **m, sv, lb@, t),
{
    let mut tasks: Vec<ScanTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv), sup_ok(**m, sv), bounds_ok(sv, lb@, nt as int), 1 <= nt <= MAX_WORKERS, t <= nt, tasks@.len() == t,
            m.nsel < usize::MAX - 1,
            forall|u: int| 0 <= u < t ==> task_ok(#[trigger] tasks@[u], *c, **m, sv, lb@, u),
        decreases nt - t,
    {
        let lo = lb[t];
        let hi = lb[t + 1];
        let task = ScanTask { c: *c, m: m.clone(), lo, hi, cur: 0, sv: Ghost(sv) };
        proof {
            assert(lb@[t as int] <= lb@[t + 1]);
            assert(scan_pre(*c, **m, lo as int, hi as int, sv));
        }
        let ghost tk0 = tasks@;
        tasks.push(task);
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies task_ok(#[trigger] tasks@[u], *c, **m, sv, lb@, u) by {
                if u < t { assert(tasks@[u] == tk0[u]); }
            }
        }
        t = t + 1;
    }
    tasks
}

/// The sign bit: `k as u64 ^ SIGN` orders signed keys as unsigned ones.
pub const SIGN: u64 = 0x8000_0000_0000_0000;

/// The position of `k` in the ascending keys `sf`, or the length when the bisection does not find it.
fn find_key(sf: &Vec<i64>, k: i64) -> (r: usize)
    ensures r <= sf@.len(), r < sf@.len() ==> sf@[r as int] == k,
{
    let mut a: usize = 0;
    let mut b: usize = sf.len();
    while a < b
        invariant a <= b <= sf@.len(),
        decreases b - a,
    {
        let mid = a + (b - a) / 2;
        if sf[mid] < k {
            a = mid + 1;
        } else {
            b = mid;
        }
    }
    if a < sf.len() && sf[a] == k { a } else { sf.len() }
}

/// Whether no two of the sorted segments `bs` share a key, so that the rows of each key lie together: the first keys
/// of the segments in ascending order (`sf`: a radix sort, whose order is checked), the rank of each segment's first
/// key in them, distinct per segment, and each segment's last key below the next first key.
fn segs_grouped(c: &Cols, bs: &Vec<usize>, Ghost(sv): Ghost<StoresView>) -> (r: bool)
    requires cols_ok(*c, sv), bounds_cover(sv, bs@),
    ensures r ==> grouped(sv),
{
    let k = bs.len() - 1;
    let mut fk: Vec<u64> = Vec::new();
    let mut q: usize = 0;
    while q < k
        invariant cols_ok(*c, sv), bounds_cover(sv, bs@), k == bs@.len() - 1, q <= k,
        decreases k - q,
    {
        proof { assert(bs@[q as int] < bs@[k as int]); }
        let f = c.lk[bs[q]];
        fk.push((f as u64) ^ SIGN);
        q = q + 1;
    }
    let srt = radix_sort(fk);
    let mut sf: Vec<i64> = Vec::new();
    let mut i: usize = 0;
    while i < srt.len()
        invariant
            i <= srt@.len(),
            forall|x: int, y: int| 0 <= x < y < sf@.len() ==> #[trigger] sf@[x] < #[trigger] sf@[y],
        decreases srt@.len() - i,
    {
        let v = (srt[i] ^ SIGN) as i64;
        let n = sf.len();
        if n == 0 || sf[n - 1] < v {
            let ghost s0 = sf@;
            sf.push(v);
            proof {
                assert forall|x: int, y: int| 0 <= x < y < sf@.len() implies #[trigger] sf@[x] < #[trigger] sf@[y] by {
                    if y == n as int {
                        if x < n - 1 { assert(s0[x] < s0[n - 1]); }
                    } else {
                        assert(s0[x] < s0[y]);
                    }
                }
            }
        }
        i = i + 1;
    }
    let ns = sf.len();
    // `own[r]`: one more than the segment whose first key has rank `r`, 0 for none
    let mut own = zeros_usize(ns);
    let mut rk: Vec<usize> = Vec::new();
    let mut q: usize = 0;
    while q < k
        invariant
            cols_ok(*c, sv), bounds_cover(sv, bs@), k == bs@.len() - 1, q <= k, ns == sf@.len(), own@.len() == ns,
            rk@.len() == q,
            forall|x: int, y: int| 0 <= x < y < sf@.len() ==> #[trigger] sf@[x] < #[trigger] sf@[y],
            forall|x: int| 0 <= x < q ==> #[trigger] rk@[x] < ns && sf@[rk@[x] as int] == lk(sv)[bs@[x] as int],
            forall|x: int| 0 <= x < q ==> own@[#[trigger] rk@[x] as int] == x + 1,
            forall|x: int| 0 <= x < q && #[trigger] rk@[x] + 1 < ns ==> lk(sv)[bs@[x + 1] - 1] < sf@[rk@[x] + 1],
            forall|x1: int, x2: int| 0 <= x1 < q && 0 <= x2 < q && #[trigger] rk@[x1] == #[trigger] rk@[x2] ==> x1 == x2,
        decreases k - q,
    {
        proof {
            assert(bs@[q as int] < bs@[q + 1]);
            assert(bs@[q + 1] <= bs@[k as int]) by { if q + 1 < k { assert(bs@[q + 1] < bs@[k as int]); } }
        }
        let f = c.lk[bs[q]];
        let r = find_key(&sf, f);
        if r >= ns {
            return false;
        }
        if own[r] != 0 {
            return false;
        }
        let l = c.lk[bs[q + 1] - 1];
        if r + 1 < ns && !(l < sf[r + 1]) {
            return false;
        }
        let ghost o0 = own@;
        let ghost r0 = rk@;
        proof {
            assert forall|x: int| 0 <= x < q implies #[trigger] r0[x] != r by {
                assert(own@[r0[x] as int] == x + 1);
            }
        }
        own.set(r, q + 1);
        rk.push(r);
        proof {
            assert forall|x: int| 0 <= x < q + 1 implies own@[#[trigger] rk@[x] as int] == x + 1 by {
                if x < q { assert(rk@[x] == r0[x]); assert(r0[x] != r); }
            }
            assert forall|x1: int, x2: int| 0 <= x1 < q + 1 && 0 <= x2 < q + 1 && #[trigger] rk@[x1] == #[trigger] rk@[x2]
                implies x1 == x2 by {
                if x1 < q && x2 < q { assert(rk@[x1] == r0[x1] && rk@[x2] == r0[x2]); }
                else if x1 < q { assert(rk@[x1] == r0[x1]); assert(r0[x1] != r); }
                else if x2 < q { assert(rk@[x2] == r0[x2]); assert(r0[x2] != r); }
            }
            assert forall|x: int| 0 <= x < q + 1 implies #[trigger] rk@[x] < ns && sf@[rk@[x] as int] == lk(sv)[bs@[x] as int] by {
                if x < q { assert(rk@[x] == r0[x]); }
            }
            assert forall|x: int| 0 <= x < q + 1 && #[trigger] rk@[x] + 1 < ns implies lk(sv)[bs@[x + 1] - 1] < sf@[rk@[x] + 1] by {
                if x < q { assert(rk@[x] == r0[x]); }
            }
        }
        q = q + 1;
    }
    proof { lemma_segs_grouped(sv, bs@, sf@, rk@); }
    true
}

/// The scan outputs of the ranges `lb`.
pub open spec fn outs_ok(m: SupMap, sv: StoresView, lb: Seq<usize>, outs: Seq<ScanOut>) -> bool {
    &&& outs.len() + 1 == lb.len()
    &&& forall|u: int| 0 <= u < outs.len() ==> scan_post(m, lb[u] as int, lb[u + 1] as int, sv, (#[trigger] outs[u]).cnt@,
            outs[u].pd@, outs[u].ds@, outs[u].sorted)
}

/// The segment bounds of the scanned ranges: 0, every pair out of order that a scan recorded or that lies at a range
/// boundary, and the row count; `None` when a scan stopped.
fn seg_bounds(c: &Cols, m: &SupMap, lb: &Vec<usize>, outs: &Vec<ScanOut>, Ghost(sv): Ghost<StoresView>) -> (r: Option<Vec<usize>>)
    requires cols_ok(*c, sv), bounds_ok(sv, lb@, outs@.len() as int), outs_ok(*m, sv, lb@, outs@),
    ensures
        r matches Some(bs) ==> bounds_cover(sv, bs@) && forall|u: int| 0 <= u < outs@.len() ==> (#[trigger] outs@[u]).sorted,
{
    let nt = outs.len();
    let nl = c.nl;
    let mut bs: Vec<usize> = Vec::new();
    bs.push(0);
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv), bounds_ok(sv, lb@, nt as int), outs_ok(*m, sv, lb@, outs@), nt == outs@.len(), nl == c.nl,
            t <= nt, bs@.len() >= 1, bs@[0] == 0, asc(bs@),
            forall|x: int| 0 <= x < bs@.len() ==> #[trigger] bs@[x] <= lb@[t as int],
            forall|u: int| 0 < u < lb@[t as int] && !#[trigger] pair_ok(sv, u) ==> has_pos(bs@, u),
            forall|u: int| 0 <= u < t ==> (#[trigger] outs@[u]).sorted,
        decreases nt - t,
    {
        if !outs[t].sorted {
            return None;
        }
        let lo = lb[t];
        let hi = lb[t + 1];
        proof {
            assert(lb@[t as int] <= lb@[t + 1]);
            assert(scan_post(*m, lo as int, hi as int, sv, outs@[t as int].cnt@, outs@[t as int].pd@, outs@[t as int].ds@, outs@[t as int].sorted));
        }
        let ghost b0 = bs@;
        if lo > 0 && lo < nl && c.lk[lo] < c.lk[lo - 1] && bs[bs.len() - 1] < lo {
            bs.push(lo);
            proof {
                assert forall|x: int, y: int| 0 <= x < y < bs@.len() implies #[trigger] bs@[x] < #[trigger] bs@[y] by {
                    if y < b0.len() { assert(b0[x] < b0[y]); } else if x < b0.len() - 1 { assert(b0[x] < b0[b0.len() - 1]); }
                }
            }
        }
        let ghost b1 = bs@;
        proof {
            assert forall|u: int| 0 < u < lo + 1 && u < nl && !#[trigger] pair_ok(sv, u) implies has_pos(bs@, u) by {
                if u < lo {
                    let x = choose|x: int| 0 <= x < b0.len() && #[trigger] b0[x] as int == u;
                    assert(bs@[x] == b0[x]);
                } else if bs@.len() > b0.len() {
                    assert(bs@[b0.len() as int] as int == u);
                } else {
                    assert(b0[b0.len() - 1] <= lo);
                    assert(bs@[b0.len() - 1] as int == u);
                }
            }
        }
        let ds = &outs[t].ds;
        let mut x: usize = 0;
        while x < ds.len()
            invariant
                desc_ok(sv, lo as int, hi as int, ds@), lo <= hi, x <= ds@.len(), bs@.len() >= 1, bs@[0] == 0, asc(bs@),
                bs@.len() == b1.len() + x, forall|y: int| 0 <= y < b1.len() ==> #[trigger] bs@[y] == b1[y],
                forall|y: int| 0 <= y < b1.len() ==> #[trigger] b1[y] <= lo,
                forall|y: int| 0 <= y < x ==> #[trigger] bs@[b1.len() + y] == ds@[y],
                forall|y: int| 0 <= y < bs@.len() ==> #[trigger] bs@[y] < hi || bs@[y] <= lo,
                x > 0 ==> bs@[bs@.len() - 1] == ds@[x - 1],
            decreases ds@.len() - x,
        {
            let d = ds[x];
            let ghost bx = bs@;
            proof {
                if x > 0 { assert(ds@[x - 1] < ds@[x as int]); }
                assert(lo < d < hi);
            }
            bs.push(d);
            proof {
                assert forall|y1: int, y2: int| 0 <= y1 < y2 < bs@.len() implies #[trigger] bs@[y1] < #[trigger] bs@[y2] by {
                    if y2 < bx.len() { assert(bx[y1] < bx[y2]); }
                    else if y1 < bx.len() {
                        if x > 0 {
                            if y1 < bx.len() - 1 { assert(bx[y1] < bx[bx.len() - 1]); }
                        } else {
                            assert(bx[y1] == b1[y1]);
                        }
                    }
                }
                assert forall|y: int| 0 <= y < x + 1 implies #[trigger] bs@[b1.len() + y] == ds@[y] by {
                    if y < x { assert(bs@[b1.len() + y] == bx[b1.len() + y]); }
                }
                assert forall|y: int| 0 <= y < b1.len() implies #[trigger] bs@[y] == b1[y] by { assert(bs@[y] == bx[y]); }
            }
            x = x + 1;
        }
        proof {
            assert forall|y: int| 0 <= y < bs@.len() implies #[trigger] bs@[y] <= lb@[t + 1] by {
                if y >= b1.len() { let z = y - b1.len(); assert(bs@[b1.len() + z] == ds@[z]); }
            }
            assert forall|u: int| 0 < u < lb@[t + 1] && !#[trigger] pair_ok(sv, u) implies has_pos(bs@, u) by {
                if u <= lo {
                    if u < nl {
                        let x = choose|x: int| 0 <= x < b1.len() && #[trigger] b1[x] as int == u;
                        assert(bs@[x] == b1[x]);
                    } else {
                        assert(lb@[t + 1] <= nl);
                    }
                } else {
                    assert(has_pos(ds@, u));
                    let y = choose|y: int| 0 <= y < ds@.len() && #[trigger] ds@[y] as int == u;
                    assert(bs@[b1.len() + y] == ds@[y]);
                }
            }
        }
        t = t + 1;
    }
    if bs[bs.len() - 1] < nl {
        let ghost b0 = bs@;
        bs.push(nl);
        proof {
            assert forall|x: int, y: int| 0 <= x < y < bs@.len() implies #[trigger] bs@[x] < #[trigger] bs@[y] by {
                if y < b0.len() { assert(b0[x] < b0[y]); } else if x < b0.len() - 1 { assert(b0[x] < b0[b0.len() - 1]); }
            }
            assert forall|u: int| 0 < u < nl && !#[trigger] pair_ok(sv, u) implies has_pos(bs@, u) by {
                let x = choose|x: int| 0 <= x < b0.len() && #[trigger] b0[x] as int == u;
                assert(bs@[x] == b0[x]);
            }
        }
    } else {
        proof { assert(bs@[bs@.len() - 1] <= lb@[nt as int]); }
    }
    Some(bs)
}

/// The most scan tasks of one call (see `supplier_counts`).
pub const SCAN_TASKS: usize = 24;

/// Lineitem rows per scan range, at least.
pub const SCAN_MIN_ROWS: usize = 65536;

/// The counts of every selected supplier over all lineitem rows, as count lists that add up to them (`parts_ok`).
pub fn supplier_counts(c: &Cols, marc: &Arc<SupMap>, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Vec<Vec<u64>>, WorkerFailure>)
    requires cols_ok(*c, sv), sup_ok(**marc, sv), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(ps) ==> parts_ok(sv, **marc, ps@),
{
    let mr: &SupMap = &**marc;
    let nl = c.nl;
    if mr.nsel == 0 {
        // no selected supplier: no list is needed
        let ps: Vec<Vec<u64>> = Vec::new();
        return Ok(ps);
    }
    if mr.nsel >= usize::MAX - 1 {
        return hashed_counts(c, marc, workers, dispatch, Ghost(sv));
    }
    // at most 24 ranges: the scan is bound by memory (the `l_suppkey` reads); measured at 64 workers, 24 tasks take
    // about 245 ms where 48 or 64 take 305-312 ms, and 16 tasks are no faster than 24. Each range has a count list of
    // every selected supplier: at most about `2 * nl` counts in all, so that zeroing the lists (page faults in many
    // threads at once) costs less than the scan
    let rows_per_sup: usize = nl / mr.nsel;
    let by_mem: usize = if rows_per_sup < 0x1000_0000 { 2 * rows_per_sup } else { SCAN_TASKS };
    let by_rows: usize = nl / SCAN_MIN_ROWS;
    let nt1: usize = if workers > SCAN_TASKS { SCAN_TASKS } else { workers };
    let nt0: usize = if by_rows < 1 { 1 } else if by_rows < nt1 { by_rows } else { nt1 };
    let nt: usize = if by_mem < 1 { 1 } else if by_mem < nt0 { by_mem } else { nt0 };
    if nt == 1 {
        let mut cnt = zeros_u64(mr.nsel + 1);
        let mut pd: Vec<Pend> = Vec::new();
        let mut ds: Vec<usize> = Vec::new();
        proof { assert(scan_pre(*c, *mr, 0, nl as int, sv)); }
        let ok = scan_range(c, mr, 0, nl, &mut cnt, &mut pd, &mut ds, 0, Ghost(sv));
        let mut lb: Vec<usize> = Vec::new();
        lb.push(0);
        lb.push(nl);
        let mut outs: Vec<ScanOut> = Vec::new();
        outs.push(ScanOut { cnt, pd, ds, sorted: ok });
        proof {
            assert(bounds_ok(sv, lb@, 1));
            assert(outs_ok(*mr, sv, lb@, outs@));
        }
        return finish_counts(c, marc, &lb, outs, workers, dispatch, Ghost(sv));
    }
    let lb = make_bounds(c, nt, Ghost(sv));
    let tasks = make_tasks(c, marc, &lb, nt, Ghost(sv));
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    proof {
        assert forall|u: int| 0 <= u < outs@.len() implies scan_post(*mr, lb@[u] as int, lb@[u + 1] as int, sv,
            (#[trigger] outs@[u]).cnt@, outs@[u].pd@, outs@[u].ds@, outs@[u].sorted) by {
            assert(task_ok(tv[u], *c, *mr, sv, lb@, u));
            assert(tv[u].post(outs@[u]));
        }
    }
    finish_counts(c, marc, &lb, outs, workers, dispatch, Ghost(sv))
}

/// The count lists from the scans of the ranges `lb`: when every scan finished and the rows of each key lie together
/// (`seg_bounds`, `segs_grouped`), each range's counts, with its deferred candidates settled by one pass over orders
/// (`defer`) when there are any; otherwise the general path computes every count.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
fn finish_counts(c: &Cols, marc: &Arc<SupMap>, lb: &Vec<usize>, outs: Vec<ScanOut>, workers: usize,
    dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>) -> (r: Result<Vec<Vec<u64>>, WorkerFailure>)
    requires
        cols_ok(*c, sv), sup_ok(**marc, sv), 1 <= workers <= MAX_WORKERS, marc.nsel < usize::MAX - 1,
        outs@.len() >= 1, bounds_ok(sv, lb@, outs@.len() as int), outs_ok(**marc, sv, lb@, outs@),
    ensures r matches Ok(ps) ==> parts_ok(sv, **marc, ps@),
{
    let mr: &SupMap = &**marc;
    let nt = outs.len();
    let bs = match seg_bounds(c, mr, lb, &outs, Ghost(sv)) {
        Some(b) => b,
        None => return hashed_counts(c, marc, workers, dispatch, Ghost(sv)),
    };
    // segments with disjoint key ranges (a sort of their first keys), else a merge of the segments
    if !segs_grouped(c, &bs, Ghost(sv)) {
        let g = match merge_grouped(c, &bs, workers, dispatch, Ghost(sv)) { Ok(g) => g, Err(e) => return Err(e) };
        if !g {
            return hashed_counts(c, marc, workers, dispatch, Ghost(sv));
        }
    }
    // the deferred candidates: one pass over orders when any task has some
    let nsel = mr.nsel;
    let mut any = false;
    let mut t: usize = 0;
    while t < nt
        invariant t <= nt, nt == outs@.len(), !any ==> forall|u: int| 0 <= u < t ==> (#[trigger] outs@[u]).pd@.len() == 0,
        decreases nt - t,
    {
        if outs[t].pd.len() > 0 {
            any = true;
        }
        t = t + 1;
    }
    let fo: Option<Flags> = if any {
        match order_flags(c, &outs, workers, dispatch, Ghost(sv)) { Ok(f) => Some(f), Err(e) => return Err(e) }
    } else {
        None
    };
    let ghost ov = outs@;
    proof {
        assert(grouped(sv));
        assert forall|u: int, ci: int| 0 <= u < nt && 0 <= ci < nsel implies #[trigger] ov[u].cnt@[ci] as int + psum(sv, ov[u].pd@, ci)
            == ksum(sv, ckey(*mr, ci), lb@[u] as int, lb@[u + 1] as int) by {
            assert(scan_post(*mr, lb@[u] as int, lb@[u + 1] as int, sv, ov[u].cnt@, ov[u].pd@, ov[u].ds@, ov[u].sorted));
        }
    }
    let mut outs = outs;
    let mut ps: Vec<Vec<u64>> = Vec::new();
    match fo {
        None => {
            // each range's list as it is (no deferred candidates), last range first
            let mut k: usize = nt;
            while k > 0
                invariant
                    cols_ok(*c, sv), sup_ok(*mr, sv), sup_ok(**marc, sv), 1 <= workers <= MAX_WORKERS, nsel == mr.nsel, k <= nt, nt == ov.len(), outs@ == ov.take(k as int),
                    bounds_ok(sv, lb@, nt as int),
                    forall|u: int| 0 <= u < nt ==> (#[trigger] ov[u]).pd@.len() == 0 && ov[u].cnt@.len() == nsel + 1,
                    forall|u: int, ci: int| 0 <= u < nt && 0 <= ci < nsel ==> #[trigger] ov[u].cnt@[ci] as int + psum(sv, ov[u].pd@, ci)
                        == ksum(sv, ckey(*mr, ci), lb@[u] as int, lb@[u + 1] as int),
                    forall|x: int| 0 <= x < ps@.len() ==> (#[trigger] ps@[x])@.len() >= nsel,
                    forall|ci: int| 0 <= ci < nsel ==> #[trigger] csum(ps@, ci, ps@.len() as int)
                        == ksum(sv, ckey(*mr, ci), lb@[k as int] as int, n_l(sv)),
                decreases k,
            {
                let ghost p0 = ps@;
                let o = match outs.pop() { Some(o) => o, None => return hashed_counts(c, marc, workers, dispatch, Ghost(sv)) };
                proof { assert(o == ov[k - 1]); }
                let ScanOut { cnt, pd: _, ds: _, sorted: _ } = o;
                ps.push(cnt);
                proof {
                    let u = k - 1;
                    assert(ov[u].pd@.len() == 0);
                    assert(lb@[u] <= lb@[u + 1]);
                    assert forall|ci: int| 0 <= ci < nsel implies #[trigger] csum(ps@, ci, ps@.len() as int)
                        == ksum(sv, ckey(*mr, ci), lb@[u] as int, n_l(sv)) by {
                        assert(ov[u].cnt@[ci] as int + psum(sv, ov[u].pd@, ci) == ksum(sv, ckey(*mr, ci), lb@[u] as int, lb@[u + 1] as int));
                        assert(psum(sv, ov[u].pd@, ci) == 0);
                        lemma_csum_push(p0, ps@[p0.len() as int], ci, p0.len() as int);
                        assert(p0.push(ps@[p0.len() as int]) == ps@);
                        lemma_ksum_split(sv, ckey(*mr, ci), lb@[u] as int, lb@[u + 1] as int, n_l(sv));
                    }
                    assert forall|x: int| 0 <= x < ps@.len() implies (#[trigger] ps@[x])@.len() >= nsel by {
                        if x < p0.len() { assert(ps@[x] == p0[x]); }
                    }
                }
                k = k - 1;
            }
            proof { assert(lb@[0] == 0); }
        },
        Some(f) => {
            // each range's list with its deferred candidates settled, in parallel tasks (last range first)
            let fa = Arc::new(f);
            let mut rt: Vec<ResolveTask> = Vec::new();
            let mut k: usize = nt;
            while k > 0
                invariant
                    cols_ok(*c, sv), flags_all(sv, *fa), sup_ok(**marc, sv), 1 <= workers <= MAX_WORKERS, nsel == mr.nsel, k <= nt, nt == ov.len(), outs@ == ov.take(k as int),
                    forall|u: int| 0 <= u < nt ==> (#[trigger] ov[u]).cnt@.len() == nsel + 1,
                    rt@.len() == nt - k,
                    forall|x: int| 0 <= x < rt@.len() ==> (#[trigger] rt@[x]).pre() && rt@[x].cnt@ == ov[nt - 1 - x].cnt@
                        && rt@[x].pd@ == ov[nt - 1 - x].pd@ && rt@[x].nsel == nsel && rt@[x].sv@ == sv,
                decreases k,
            {
                let o = match outs.pop() { Some(o) => o, None => return hashed_counts(c, marc, workers, dispatch, Ghost(sv)) };
                proof { assert(o == ov[k - 1]); }
                let ScanOut { cnt, pd, ds: _, sorted: _ } = o;
                rt.push(ResolveTask { c: *c, f: fa.clone(), cnt, pd, nsel, sv: Ghost(sv) });
                k = k - 1;
            }
            let ghost rtv = rt@;
            let mut rs = match fork_join(dispatch, rt) { Ok(v) => v, Err(e) => return Err(e) };
            // first range first: the last task's list
            let ghost rv = rs@;
            let mut j: usize = 0;
            while j < nt
                invariant
                    cols_ok(*c, sv), sup_ok(*mr, sv), sup_ok(**marc, sv), 1 <= workers <= MAX_WORKERS, nsel == mr.nsel, j <= nt, nt == ov.len(), rv.len() == nt, rtv.len() == nt,
                    rs@ == rv.take(nt - j), bounds_ok(sv, lb@, nt as int),
                    forall|x: int| 0 <= x < nt ==> (#[trigger] rtv[x]).post(rv[x]) && rtv[x].cnt@ == ov[nt - 1 - x].cnt@
                        && rtv[x].pd@ == ov[nt - 1 - x].pd@ && rtv[x].nsel == nsel && rtv[x].sv@ == sv,
                    forall|u: int, ci: int| 0 <= u < nt && 0 <= ci < nsel ==> #[trigger] ov[u].cnt@[ci] as int + psum(sv, ov[u].pd@, ci)
                        == ksum(sv, ckey(*mr, ci), lb@[u] as int, lb@[u + 1] as int),
                    ps@.len() == j,
                    forall|x: int| 0 <= x < ps@.len() ==> (#[trigger] ps@[x])@.len() >= nsel,
                    forall|ci: int| 0 <= ci < nsel ==> #[trigger] csum(ps@, ci, ps@.len() as int)
                        == ksum(sv, ckey(*mr, ci), 0, lb@[j as int] as int),
                decreases nt - j,
            {
                let ghost p0 = ps@;
                let ro = match rs.pop() { Some(o) => o, None => return hashed_counts(c, marc, workers, dispatch, Ghost(sv)) };
                proof { assert(ro == rv[nt - 1 - j]); }
                let v = match ro { Some(v) => v, None => return hashed_counts(c, marc, workers, dispatch, Ghost(sv)) };
                ps.push(v);
                proof {
                    let x = nt - 1 - j;
                    assert(rtv[x].post(rv[x]));
                    assert(nt - 1 - x == j);
                    assert(lb@[j as int] <= lb@[j + 1]);
                    assert forall|ci: int| 0 <= ci < nsel implies #[trigger] csum(ps@, ci, ps@.len() as int)
                        == ksum(sv, ckey(*mr, ci), 0, lb@[j + 1] as int) by {
                        assert(ov[j as int].cnt@[ci] as int + psum(sv, ov[j as int].pd@, ci)
                            == ksum(sv, ckey(*mr, ci), lb@[j as int] as int, lb@[j + 1] as int));
                        lemma_csum_push(p0, ps@[p0.len() as int], ci, p0.len() as int);
                        assert(p0.push(ps@[p0.len() as int]) == ps@);
                        lemma_ksum_split(sv, ckey(*mr, ci), 0, lb@[j as int] as int, lb@[j + 1] as int);
                    }
                    assert forall|x2: int| 0 <= x2 < ps@.len() implies (#[trigger] ps@[x2])@.len() >= nsel by {
                        if x2 < p0.len() { assert(ps@[x2] == p0[x2]); }
                    }
                }
                j = j + 1;
            }
        },
    }
    Ok(ps)
}
} // verus!
