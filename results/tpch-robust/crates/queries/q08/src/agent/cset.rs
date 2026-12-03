//! The customer and supplier tests by key, built once per call so that a candidate row pays one memory access per
//! dimension instead of a chain of key lookups:
//!
//! - `CSet`: whether some customer of region `$2` has a key. From the customer rows' region bits (`cin`): through a
//!   `LINEAR` index (key = first key + row), through a key bitmap over the key range when the keys are sorted and
//!   their range is at most `DENSE_BITS` bits per row (`dense`), else through a `HASH` index over the `cin` rows.
//! - `supp_bits`: per supplier row, whether its nation exists (`snat`) and whether that nation is named `$1`
//!   (`sthen`); one task per range of 64-row words, each allocating its words.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::line::*;
use crate::agent::cols::*;
use crate::agent::lookup::*;
use crate::agent::common::bits::*;
use crate::agent::common::keyindex::*;

verus! {

/// Key-range bits per customer row up to which a sorted key column gets a key bitmap.
pub const DENSE_BITS: usize = 32;

// ------------------------------------------------------------------------------------------------ customers

/// Some customer of region `$2` has key `k`.
pub open spec fn ckey_in(sv: StoresView, ps: Seq<Literal>, k: int) -> bool {
    exists|c: int| 0 <= c < n_c(sv) && c_key(sv)[c] as int == k && #[trigger] cust_in(sv, ps, c)
}

/// Some row `q < m` selected by `sel` holds key `k`.
pub open spec fn key_sel(keys: Seq<i64>, sel: Seq<u64>, m: int, k: int) -> bool {
    exists|q: int| 0 <= q < m && keys[q] as int == k && #[trigger] word_bit(sel, q)
}

pub struct CSet {
    pub dense: bool,
    pub ix: Arc<KeyIndex>,
    pub cin: Vec<u64>,
    pub base: i64,
    pub span: usize,
    pub bits: Vec<u64>,
}

pub open spec fn cin_ok(cin: Seq<u64>, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& 64 * cin.len() >= n_c(sv)
    &&& forall|r: int| 0 <= r < n_c(sv) ==> #[trigger] word_bit(cin, r) == cust_in(sv, ps, r)
}

pub open spec fn cset_ok(s: CSet, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& cin_ok(s.cin@, sv, ps)
    &&& !s.dense ==> cix_ok(*s.ix, sv, ps)
    &&& s.dense ==> 64 * s.bits@.len() >= s.span
        && (forall|x: int| 0 <= x < s.span ==> #[trigger] word_bit(s.bits@, x) == ckey_in(sv, ps, s.base + x))
        && (forall|k: int| ckey_in(sv, ps, k) ==> s.base <= k < s.base + s.span)
}

/// Whether some customer of region `$2` has key `k`.
#[inline]
pub fn cset_has(s: &CSet, k: i64, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (b: bool)
    requires cset_ok(*s, sv, ps), keys_ok(sv),
    ensures b == ckey_in(sv, ps, k as int),
    no_unwind
{
    if s.dense {
        let off = (k as i128) - (s.base as i128);
        if 0 <= off && off < s.span as i128 {
            let x = off as usize;
            proof { assert(s.base + x == k as int); }
            let w = s.bits[x / 64];
            let u = (x % 64) as u64;
            proof { assert((w >> u) & 1 <= 1) by (bit_vector); }
            let b = (w >> u) & 1 == 1;
            proof {
                assert(b == word_bit(s.bits@, x as int));
                assert(word_bit(s.bits@, x as int) == ckey_in(sv, ps, s.base + x));
            }
            return b;
        }
        return false;
    }
    match lookup(&*s.ix, k) {
        Some(r) => {
            let w = s.cin[r / 64];
            let u = (r % 64) as u64;
            proof { assert((w >> u) & 1 <= 1) by (bit_vector); }
            let b = (w >> u) & 1 == 1;
            proof {
                assert(b == word_bit(s.cin@, r as int));
                if !b {
                    assert forall|c: int| 0 <= c < n_c(sv) && c_key(sv)[c] as int == k as int implies !#[trigger] cust_in(sv, ps, c) by {
                        assert(c_key(sv)[c] == c_key(sv)[r as int]);
                    }
                }
            }
            b
        },
        None => {
            proof {
                assert forall|c: int| 0 <= c < n_c(sv) && c_key(sv)[c] as int == k as int implies !#[trigger] cust_in(sv, ps, c) by {
                    if cust_in(sv, ps, c) { assert(word_bit((*s.ix).sel@, c)); }
                }
            }
            false
        },
    }
}

/// `v` with bit `x` set.
fn set_word_bit(v: &mut Vec<u64>, x: usize)
    requires x / 64 < old(v)@.len(),
    ensures
        final(v)@.len() == old(v)@.len(),
        forall|y: int| #[trigger] word_bit(final(v)@, y) == (word_bit(old(v)@, y) || y == x),
{
    let i = x / 64;
    let u = (x % 64) as u64;
    let w = v[i];
    let nw = w | (1u64 << u);
    let ghost v0 = v@;
    v.set(i, nw);
    proof {
        assert forall|y: int| #[trigger] word_bit(v@, y) == (word_bit(v0, y) || y == x) by {
            if 0 <= y && y / 64 < v0.len() {
                let uy = (y % 64) as u64;
                if y / 64 == i {
                    assert(((w | (1u64 << u)) >> uy) & 1u64 == 1u64 <==> ((w >> uy) & 1u64 == 1u64 || uy == u)) by (bit_vector)
                        requires u < 64, uy < 64;
                    if uy == u { assert(y == x); }
                } else {
                    assert(v@[y / 64] == v0[y / 64]);
                    assert(y != x);
                }
            }
        }
    }
}

/// `nw` zero words.
fn zero_words(nw: usize) -> (v: Vec<u64>)
    ensures v@.len() == nw, forall|y: int| !#[trigger] word_bit(v@, y),
{
    let v = vec![0u64; nw];
    proof {
        assert forall|y: int| !#[trigger] word_bit(v@, y) by {
            if 0 <= y && y / 64 < nw {
                assert(cloned(0u64, v@[y / 64]));
                lemma_bit_zero((y % 64) as u64);
            }
        }
    }
    v
}

/// The key bitmap of the rows selected by `sel` over the keys `base .. base + span`, or none when a selected key lies
/// outside that range.
pub fn dense_bits(keys: &[i64], n: usize, sel: &Vec<u64>, base: i64, span: usize) -> (r: Option<Vec<u64>>)
    requires keys@.len() == n, 64 * sel@.len() >= n,
    ensures
        r matches Some(b) ==> 64 * b@.len() >= span
            && (forall|x: int| 0 <= x < span ==> #[trigger] word_bit(b@, x) == key_sel(keys@, sel@, n as int, base + x))
            && (forall|q: int| 0 <= q < n && #[trigger] word_bit(sel@, q) ==> base <= keys@[q] < base + span),
{
    let nw = span / 64 + 1;
    let mut b = zero_words(nw);
    let mut q: usize = 0;
    while q < n
        invariant
            keys@.len() == n, 64 * sel@.len() >= n, q <= n, b@.len() == nw, nw == span / 64 + 1,
            forall|x: int| 0 <= x < span ==> #[trigger] word_bit(b@, x) == key_sel(keys@, sel@, q as int, base + x),
            forall|x: int| span <= x ==> !#[trigger] word_bit(b@, x),
            forall|p: int| 0 <= p < q && #[trigger] word_bit(sel@, p) ==> base <= keys@[p] < base + span,
        decreases n - q,
    {
        let w = sel[q / 64];
        let u = (q % 64) as u64;
        proof { assert((w >> u) & 1 <= 1) by (bit_vector); }
        let on = (w >> u) & 1 == 1;
        proof { assert(on == word_bit(sel@, q as int)); }
        let ghost b0 = b@;
        if on {
            let off = (keys[q] as i128) - (base as i128);
            if off < 0 || off >= span as i128 {
                return None;
            }
            let x = off as usize;
            set_word_bit(&mut b, x);
            proof {
                assert forall|y: int| 0 <= y < span implies #[trigger] word_bit(b@, y) == key_sel(keys@, sel@, q + 1, base + y) by {
                    if y == x {
                        assert(keys@[q as int] as int == base + y && word_bit(sel@, q as int));
                    } else {
                        if key_sel(keys@, sel@, q + 1, base + y) {
                            let p = choose|p: int| 0 <= p < q + 1 && keys@[p] as int == base + y && #[trigger] word_bit(sel@, p);
                            assert(p != q);
                        }
                        if key_sel(keys@, sel@, q as int, base + y) {
                            let p = choose|p: int| 0 <= p < q && keys@[p] as int == base + y && #[trigger] word_bit(sel@, p);
                            assert(0 <= p < q + 1);
                        }
                    }
                }
            }
        } else {
            proof {
                assert forall|y: int| 0 <= y < span implies #[trigger] word_bit(b@, y) == key_sel(keys@, sel@, q + 1, base + y) by {
                    if key_sel(keys@, sel@, q + 1, base + y) {
                        let p = choose|p: int| 0 <= p < q + 1 && keys@[p] as int == base + y && #[trigger] word_bit(sel@, p);
                        assert(p != q);
                    }
                    if key_sel(keys@, sel@, q as int, base + y) {
                        let p = choose|p: int| 0 <= p < q && keys@[p] as int == base + y && #[trigger] word_bit(sel@, p);
                        assert(0 <= p < q + 1);
                    }
                }
            }
        }
        q = q + 1;
    }
    proof { assert(64 * nw >= span); }
    Some(b)
}

/// A copy of a bitmap.
pub fn copy_bits(v: &Vec<u64>) -> (w: Vec<u64>)
    ensures w@ == v@,
{
    let mut w: Vec<u64> = Vec::with_capacity(v.len());
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), w@ == v@.subrange(0, i as int),
        decreases v@.len() - i,
    {
        w.push(v[i]);
        i = i + 1;
    }
    proof { assert(w@ =~= v@); }
    w
}

/// The key bitmap of the customers of region `$2` over the range of the first and last customer keys, when that
/// range is at most `DENSE_BITS` bits per customer and holds every key of such a customer (`base`, `span`, bits).
fn try_dense(c: &Cols, cin: &Vec<u64>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Option<(i64, usize, Vec<u64>)>)
    requires cols_ok(*c, sv), cin_ok(cin@, sv, ps),
    ensures
        r matches Some(t) ==> 64 * t.2@.len() >= t.1
            && (forall|x: int| 0 <= x < t.1 ==> #[trigger] word_bit(t.2@, x) == ckey_in(sv, ps, t.0 + x))
            && (forall|k: int| ckey_in(sv, ps, k) ==> t.0 <= k < t.0 + t.1),
{
    let n = c.nc;
    if n == 0 {
        return None;
    }
    let base = c.c_key[0];
    let top = c.c_key[n - 1];
    let width = (top as i128) - (base as i128) + 1;
    if !((width as u128) <= (n as u128) * (DENSE_BITS as u128) && width <= usize::MAX as i128 && width > 0) {
        return None;
    }
    let span = width as usize;
    match dense_bits(c.c_key, n, cin, base, span) {
        Some(bits) => {
            proof {
                assert forall|x: int| 0 <= x < span implies #[trigger] word_bit(bits@, x) == ckey_in(sv, ps, base + x) by {
                    if key_sel(c_key(sv), cin@, n as int, base + x) {
                        let q = choose|q: int| 0 <= q < n && c_key(sv)[q] as int == base + x && #[trigger] word_bit(cin@, q);
                        assert(cust_in(sv, ps, q));
                    }
                    if ckey_in(sv, ps, base + x) {
                        let q = choose|q: int| 0 <= q < n_c(sv) && c_key(sv)[q] as int == base + x && #[trigger] cust_in(sv, ps, q);
                        assert(word_bit(cin@, q));
                    }
                }
                assert forall|k: int| ckey_in(sv, ps, k) implies base <= k < base + span by {
                    let q = choose|q: int| 0 <= q < n_c(sv) && c_key(sv)[q] as int == k && #[trigger] cust_in(sv, ps, q);
                    assert(word_bit(cin@, q));
                }
            }
            Some((base, span, bits))
        },
        None => None,
    }
}

/// The customer set with the key bitmap instead of a sorted search (one serial pass over the customers; worth it when
/// the scan tests many orders' customers).
pub fn upgrade_cset(c: &Cols, cs: Arc<CSet>, cin: Vec<u64>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Arc<CSet>)
    requires cols_ok(*c, sv), cset_ok(*cs, sv, ps), cin_ok(cin@, sv, ps),
    ensures cset_ok(*r, sv, ps),
{
    if cs.dense || cs.ix.mode != SORTED {
        return cs;
    }
    match try_dense(c, &cin, Ghost(sv), Ghost(ps)) {
        Some((base, span, bits)) => Arc::new(CSet { dense: true, ix: cs.ix.clone(), cin, base, span, bits }),
        None => cs,
    }
}

/// The customer set from the region bits `cin` and the layout of the customer keys: LINEAR or SORTED, else HASH over
/// the customers of region `$2`.
pub fn build_cset(c: &Cols, cin: Vec<u64>, lay: Layout, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<CSet, WorkerFailure>)
    requires
        cols_ok(*c, sv), keys_ok(sv), 1 <= workers <= MAX_WORKERS,
        layout_ok(lay, c_key(sv), n_c(sv) as int), cin_ok(cin@, sv, ps),
    ensures r matches Ok(s) ==> cset_ok(s, sv, ps),
{
    let n = c.nc;
    match ordered_index(c.c_key, n, lay, true) {
        Some(ix) => {
            proof {
                assert forall|q: int| 0 <= q < n_c(sv) implies #[trigger] word_bit(ix.sel@, q) by { lemma_ones(n as nat, q); }
            }
            return Ok(CSet { dense: false, ix: Arc::new(ix), cin, base: 0, span: 0, bits: Vec::new() });
        },
        None => {},
    }
    let sel = copy_bits(&cin);
    let ix = match hash_index(c.c_key, n, sel, tasks_of(n, workers), dispatch) {
        Ok(ix) => ix,
        Err(e) => { return Err(e); },
    };
    Ok(CSet { dense: false, ix, cin, base: 0, span: 0, bits: Vec::new() })
}

/// Tasks for a pass over `n` rows: one per 65536 rows, at most `workers`.
pub fn tasks_of(n: usize, workers: usize) -> (t: usize)
    requires 1 <= workers <= MAX_WORKERS,
    ensures 1 <= t <= workers,
{
    let t = n / 65536;
    if t < 1 { 1 } else if t > workers { workers } else { t }
}

// ------------------------------------------------------------------------------------------------ suppliers

/// Supplier row `s` has a nation row.
pub open spec fn supp_nat(sv: StoresView, s: int) -> bool {
    exists|n: int| 0 <= n < n_n(sv) && #[trigger] n_key(sv)[n] == s_nat(sv)[s]
}

/// Supplier row `s` has a nation row named `$1`.
pub open spec fn supp_then(sv: StoresView, ps: Seq<Literal>, s: int) -> bool {
    exists|n: int| 0 <= n < n_n(sv) && #[trigger] n_key(sv)[n] == s_nat(sv)[s] && n_name(sv, n) == nat_of(ps)
}

pub open spec fn supp_want(sv: StoresView, ps: Seq<Literal>, then: bool) -> Seq<bool> {
    Seq::new(n_s(sv), |s: int| if then { supp_then(sv, ps, s) } else { supp_nat(sv, s) })
}

/// The supplier flag of row `r`.
#[inline]
fn supp_test(c: &Cols, nix: &KeyIndex, rthen: &Vec<bool>, r: usize, then: bool, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (b: bool)
    requires
        cols_ok(*c, sv), keys_ok(sv), all_sel(*nix, n_key(sv), n_n(sv)), r < c.ns,
        rthen@.len() == n_n(sv), forall|n: int| 0 <= n < n_n(sv) ==> #[trigger] rthen@[n] == (n_name(sv, n) == nat_of(ps)),
    ensures b == supp_want(sv, ps, then)[r as int],
    no_unwind
{
    match lookup(nix, c.s_nat[r]) {
        Some(n2) => {
            proof { assert(n_key(sv)[n2 as int] == s_nat(sv)[r as int]); }
            if then {
                let b = rthen[n2];
                proof {
                    if !b {
                        assert forall|m: int| 0 <= m < n_n(sv) && #[trigger] n_key(sv)[m] == s_nat(sv)[r as int]
                            implies n_name(sv, m) != nat_of(ps) by {
                            assert(n_key(sv)[m] == n_key(sv)[n2 as int]);
                        }
                    }
                }
                b
            } else {
                true
            }
        },
        None => {
            proof {
                assert forall|m: int| 0 <= m < n_n(sv) implies #[trigger] n_key(sv)[m] != s_nat(sv)[r as int] by {
                    assert(word_bit(nix.sel@, m));
                }
            }
            false
        },
    }
}

/// Words `w_lo..w_hi` of one supplier flag.
pub struct SuppSelTask {
    pub c: Cols,
    pub nix: Arc<KeyIndex>,
    pub rthen: Arc<Vec<bool>>,
    pub then: bool,
    pub w_lo: usize,
    pub w_hi: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for SuppSelTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@) && keys_ok(self.sv@)
        &&& all_sel(*self.nix, n_key(self.sv@), n_n(self.sv@))
        &&& (*self.rthen)@.len() == n_n(self.sv@)
        &&& forall|n: int| 0 <= n < n_n(self.sv@) ==> #[trigger] (*self.rthen)@[n] == (n_name(self.sv@, n) == nat_of(self.ps@))
        &&& self.w_lo <= self.w_hi && 64 * self.w_hi <= self.c.ns + 63
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        words_ok(out@, supp_want(self.sv@, self.ps@, self.then), self.c.ns as int, self.w_lo as int, self.w_hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.w_lo as u64, self.w_hi as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let c = &self.c;
        let nix: &KeyIndex = &*self.nix;
        let rthen: &Vec<bool> = &*self.rthen;
        let then = self.then;
        let ghost (sv, ps) = (self.sv@, self.ps@);
        let n = c.ns;
        let mut out: Vec<u64> = Vec::with_capacity(self.w_hi - self.w_lo);
        let mut w = self.w_lo;
        while w < self.w_hi
            invariant
                cols_ok(*c, sv), keys_ok(sv), all_sel(*nix, n_key(sv), n_n(sv)), n == c.ns, then == self.then,
                rthen@.len() == n_n(sv), forall|m: int| 0 <= m < n_n(sv) ==> #[trigger] rthen@[m] == (n_name(sv, m) == nat_of(ps)),
                self.w_lo <= w <= self.w_hi, 64 * self.w_hi <= n + 63, out@.len() == w - self.w_lo,
                forall|r: int| 64 * self.w_lo <= r < 64 * w && r < n ==>
                    #[trigger] bit(out@[r / 64 - self.w_lo], (r % 64) as u64) == supp_want(sv, ps, then)[r],
            decreases self.w_hi - w,
        {
            let lo = 64 * w;
            let hi = if n - lo > 64 { lo + 64 } else { n };
            let mut m: u64 = 0;
            let mut r = lo;
            proof {
                assert forall|u: u64| u < 64 implies !#[trigger] bit(0u64, u) by { lemma_bit_zero(u); }
            }
            while r < hi
                invariant
                    cols_ok(*c, sv), keys_ok(sv), all_sel(*nix, n_key(sv), n_n(sv)), n == c.ns,
                    rthen@.len() == n_n(sv), forall|q: int| 0 <= q < n_n(sv) ==> #[trigger] rthen@[q] == (n_name(sv, q) == nat_of(ps)),
                    lo == 64 * w, lo <= r <= hi <= n, hi <= lo + 64,
                    forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (lo + u < r && supp_want(sv, ps, then)[lo + u]),
                decreases hi - r,
            {
                let b = supp_test(c, nix, rthen, r, then, Ghost(sv), Ghost(ps));
                let x: u64 = if b { 1 } else { 0 };
                let t = (r - lo) as u64;
                let ghost m0 = m;
                m = m | (x << t);
                proof {
                    assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (lo + u < r + 1 && supp_want(sv, ps, then)[lo + u]) by {
                        lemma_bit_set(m0, x, t, u);
                    }
                }
                r = r + 1;
            }
            let ghost out0 = out@;
            out.push(m);
            proof {
                assert forall|r: int| 64 * self.w_lo <= r < 64 * (w + 1) && r < n implies
                    #[trigger] bit(out@[r / 64 - self.w_lo], (r % 64) as u64) == supp_want(sv, ps, then)[r] by {
                    if r < 64 * w {
                        assert(out@[r / 64 - self.w_lo] == out0[r / 64 - self.w_lo]);
                    } else {
                        assert(r / 64 == w);
                        let u = (r - 64 * w) as u64;
                        assert(r % 64 == u);
                    }
                }
            }
            w = w + 1;
        }
        out
    }
}

/// One supplier flag of every supplier row (`then`: named `$1`, else: has a nation), in `workers` tasks.
pub fn supp_bits(c: &Cols, nix: Arc<KeyIndex>, rthen: Arc<Vec<bool>>, then: bool, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<Vec<u64>, WorkerFailure>)
    requires
        cols_ok(*c, sv), keys_ok(sv), all_sel(*nix, n_key(sv), n_n(sv)), 1 <= workers <= MAX_WORKERS,
        (*rthen)@.len() == n_n(sv), forall|n: int| 0 <= n < n_n(sv) ==> #[trigger] (*rthen)@[n] == (n_name(sv, n) == nat_of(ps)),
    ensures r matches Ok(bits) ==> 64 * bits@.len() >= n_s(sv)
        && forall|x: int| 0 <= x < n_s(sv) ==> #[trigger] word_bit(bits@, x) == supp_want(sv, ps, then)[x],
{
    let n = c.ns;
    let nw = n / 64 + if n % 64 != 0 { 1 } else { 0 };
    let mut tasks: Vec<SuppSelTask> = Vec::new();
    let mut w_lo: usize = 0;
    let mut k: usize = 0;
    while k < workers
        invariant
            cols_ok(*c, sv), keys_ok(sv), all_sel(*nix, n_key(sv), n_n(sv)), n == c.ns, 1 <= workers <= MAX_WORKERS, k <= workers,
            (*rthen)@.len() == n_n(sv), forall|q: int| 0 <= q < n_n(sv) ==> #[trigger] (*rthen)@[q] == (n_name(sv, q) == nat_of(ps)),
            nw == n / 64 + if n % 64 != 0 { 1int } else { 0int },
            tasks@.len() == k, w_lo == split_at(nw as int, workers as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && tasks@[t].c == *c && tasks@[t].sv@ == sv && tasks@[t].ps@ == ps
                && tasks@[t].then == then
                && tasks@[t].w_lo == split_at(nw as int, workers as int, t)
                && tasks@[t].w_hi == split_at(nw as int, workers as int, t + 1),
        decreases workers - k,
    {
        proof { lemma_split(nw as int, workers as int, k as int); }
        let w_hi = w_lo + nw / workers + if k < nw % workers { 1 } else { 0 };
        tasks.push(SuppSelTask { c: *c, nix: nix.clone(), rthen: rthen.clone(), then, w_lo, w_hi, sv: Ghost(sv), ps: Ghost(ps) });
        w_lo = w_hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|u: int| 0 <= u < workers implies words_ok(#[trigger] outs@[u]@, supp_want(sv, ps, then), n as int,
            split_at(nw as int, workers as int, u), split_at(nw as int, workers as int, u + 1)) by {
            assert(tasks0[u].post(outs@[u]));
        }
    }
    let bits = concat_words(outs, n, nw, workers, Ghost(supp_want(sv, ps, then)));
    Ok(bits)
}

} // verus!
