//! The per-call directories of the small dimension tables and the order-date selection.
//!
//! - `NatDir`: per nation row, whether its region (found through the region key index) is named `$2` and
//!   whether its name is `$1`.
//! - `cust_bits`, `ord_bits`: one bit per customer row in region `$2`, one bit per orders row dated inside the
//!   window whose customer is in region `$2` (one task per range of 64-row words, each allocating its words); a hashed
//!   customer or orders index holds only those rows (the rows that can join).
//! - `all_sel`: an index built over every row (`LINEAR`, `SORTED`, or `HASH` from the all-rows bitmap).
use vstd::prelude::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::link::query::text_at;
use crate::agent::tables::*;
use crate::agent::line::*;
use crate::agent::cols::*;
use crate::agent::common::bits::*;
use crate::agent::common::text::{text_eq_at, tview};
use crate::agent::common::keyindex::*;
use crate::agent::cset::*;
use crate::agent::acc::{okf, dsel};
use crate::agent::partpass::{CW, CSHIFT, khash, lemma_key_group};
use std::sync::Arc;

verus! {

/// The index answers for every row of a column with `n` rows.
pub open spec fn all_sel(ix: KeyIndex, keys: Seq<i64>, n: nat) -> bool {
    &&& index_ok(ix)
    &&& ix.keys@ == keys
    &&& ix.n == n
    &&& forall|r: int| 0 <= r < n ==> #[trigger] word_bit(ix.sel@, r)
}

// ------------------------------------------------------------------------------------------------ nations

/// Nation row `n` lies in a region named `$2`.
pub open spec fn in_region(sv: StoresView, ps: Seq<Literal>, n: int) -> bool {
    exists|r: int| 0 <= r < n_r(sv) && #[trigger] reg_hit(sv, ps, r, n)
}

/// The region and name flags of every nation row.
pub struct NatDir {
    pub rin: Vec<bool>,
    pub rthen: Vec<bool>,
}

pub open spec fn natdir_ok(d: NatDir, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& d.rin@.len() == n_n(sv)
    &&& forall|n: int| 0 <= n < n_n(sv) ==> #[trigger] d.rin@[n] == in_region(sv, ps, n)
    &&& d.rthen@.len() == n_n(sv)
    &&& forall|n: int| 0 <= n < n_n(sv) ==> #[trigger] d.rthen@[n] == (n_name(sv, n) == nat_of(ps))
}

/// Region and name flags of one nation row.
fn nat_flags(c: &Cols, rix: &KeyIndex, n: usize, pnat: &[u8], preg: &[u8], Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: (bool, bool))
    requires
        cols_ok(*c, sv), keys_ok(sv), all_sel(*rix, r_key(sv), n_r(sv)), n < c.nn,
        pnat@ == nat_of(ps), preg@ == reg_of(ps),
    ensures r.0 == in_region(sv, ps, n as int), r.1 == (n_name(sv, n as int) == nat_of(ps)),
{
    let nat_len = pnat.len();
    let reg_len = preg.len();
    let then = text_eq_at(c.n_noffs, c.n_nbytes, c.n_nnb, n, pnat, nat_len, Ghost(n_n(sv) as int));
    let inr = match lookup(rix, c.n_reg[n]) {
        Some(r) => {
            let eq = text_eq_at(c.r_noffs, c.r_nbytes, c.r_nnb, r, preg, reg_len, Ghost(n_r(sv) as int));
            proof {
                assert(r_name(sv, r as int) == text_at(tview(c.r_noffs@, c.r_nbytes@), r as int));
                if eq {
                    assert(reg_hit(sv, ps, r as int, n as int));
                } else {
                    assert forall|x: int| 0 <= x < n_r(sv) implies !#[trigger] reg_hit(sv, ps, x, n as int) by {
                        if reg_hit(sv, ps, x, n as int) {
                            assert(r_key(sv)[x] == r_key(sv)[r as int]);
                        }
                    }
                }
            }
            eq
        },
        None => {
            proof {
                assert forall|x: int| 0 <= x < n_r(sv) implies !#[trigger] reg_hit(sv, ps, x, n as int) by {
                    assert(word_bit(rix.sel@, x));
                }
            }
            false
        },
    };
    (inr, then)
}

/// Build the nation flags.
pub fn build_natdir(c: &Cols, rix: &KeyIndex, pnat: &[u8], preg: &[u8], Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (d: NatDir)
    requires cols_ok(*c, sv), keys_ok(sv), all_sel(*rix, r_key(sv), n_r(sv)), pnat@ == nat_of(ps), preg@ == reg_of(ps),
    ensures natdir_ok(d, sv, ps),
{
    let mut rin: Vec<bool> = Vec::new();
    let mut rthen: Vec<bool> = Vec::new();
    let mut n: usize = 0;
    while n < c.nn
        invariant
            cols_ok(*c, sv), keys_ok(sv), all_sel(*rix, r_key(sv), n_r(sv)), n <= c.nn,
            pnat@ == nat_of(ps), preg@ == reg_of(ps),
            rin@.len() == n, rthen@.len() == n,
            forall|m: int| 0 <= m < n ==> #[trigger] rin@[m] == in_region(sv, ps, m),
            forall|m: int| 0 <= m < n ==> #[trigger] rthen@[m] == (n_name(sv, m) == nat_of(ps)),
        decreases c.nn - n,
    {
        let (inr, then) = nat_flags(c, rix, n, pnat, preg, Ghost(sv), Ghost(ps));
        rin.push(inr);
        rthen.push(then);
        n = n + 1;
    }
    NatDir { rin, rthen }
}

// ------------------------------------------------------------------------------------------------ selections

/// Customer row `c` lies in a nation of region `$2`.
pub open spec fn cust_in(sv: StoresView, ps: Seq<Literal>, c: int) -> bool {
    exists|n1: int| 0 <= n1 < n_n(sv) && n_key(sv)[n1] == c_nat(sv)[c] && #[trigger] in_region(sv, ps, n1)
}

/// Orders row `o` is dated inside the window and its customer lies in region `$2`.
pub open spec fn ord_sel(sv: StoresView, ps: Seq<Literal>, o: int) -> bool {
    date_in(o_date(sv)[o]) && exists|c: int| 0 <= c < n_c(sv) && c_key(sv)[c] == o_cust(sv)[o] && #[trigger] cust_in(sv, ps, c)
}

pub open spec fn cust_want(sv: StoresView, ps: Seq<Literal>) -> Seq<bool> { Seq::new(n_c(sv), |c: int| cust_in(sv, ps, c)) }
pub open spec fn ord_want(sv: StoresView, ps: Seq<Literal>, kf: Seq<u64>, kfon: bool) -> Seq<bool> {
    Seq::new(n_o(sv), |o: int| dsel(sv, ps, kf, kfon, o))
}

/// The customer index answers for every customer of region `$2`.
pub open spec fn cix_ok(ix: KeyIndex, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& index_ok(ix) && ix.keys@ == c_key(sv) && ix.n == n_c(sv)
    &&& forall|c: int| 0 <= c < n_c(sv) && #[trigger] cust_in(sv, ps, c) ==> word_bit(ix.sel@, c)
}

/// Whether customer row `cr` lies in region `$2` (its nation through the nation index, then the flag).
#[inline]
pub fn cust_test(c: &Cols, nix: &KeyIndex, rin: &Vec<bool>, cr: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (b: bool)
    requires
        cols_ok(*c, sv), keys_ok(sv), all_sel(*nix, n_key(sv), n_n(sv)), cr < c.nc,
        rin@.len() == n_n(sv), forall|n: int| 0 <= n < n_n(sv) ==> #[trigger] rin@[n] == in_region(sv, ps, n),
    ensures b == cust_in(sv, ps, cr as int),
    no_unwind
{
    match lookup(nix, c.c_nat[cr]) {
        Some(n1) => {
            let b = rin[n1];
            proof {
                if !b {
                    assert forall|m: int| 0 <= m < n_n(sv) && n_key(sv)[m] == c_nat(sv)[cr as int] implies !#[trigger] in_region(sv, ps, m) by {
                        assert(n_key(sv)[m] == n_key(sv)[n1 as int]);
                    }
                }
            }
            b
        },
        None => {
            proof {
                assert forall|m: int| 0 <= m < n_n(sv) && n_key(sv)[m] == c_nat(sv)[cr as int] implies !#[trigger] in_region(sv, ps, m) by {
                    assert(word_bit(nix.sel@, m));
                }
            }
            false
        },
    }
}

/// Words `w_lo..w_hi` of the region test of the customer rows.
pub struct CustSelTask {
    pub c: Cols,
    pub nix: Arc<KeyIndex>,
    pub rin: Arc<Vec<bool>>,
    pub w_lo: usize,
    pub w_hi: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for CustSelTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@) && keys_ok(self.sv@)
        &&& all_sel(*self.nix, n_key(self.sv@), n_n(self.sv@))
        &&& (*self.rin)@.len() == n_n(self.sv@)
        &&& forall|n: int| 0 <= n < n_n(self.sv@) ==> #[trigger] (*self.rin)@[n] == in_region(self.sv@, self.ps@, n)
        &&& self.w_lo <= self.w_hi && 64 * self.w_hi <= self.c.nc + 63
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        words_ok(out@, cust_want(self.sv@, self.ps@), self.c.nc as int, self.w_lo as int, self.w_hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.w_lo as u64, self.w_hi as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let c = &self.c;
        let nix: &KeyIndex = &*self.nix;
        let rin: &Vec<bool> = &*self.rin;
        let ghost (sv, ps) = (self.sv@, self.ps@);
        let n = c.nc;
        let mut out: Vec<u64> = Vec::with_capacity(self.w_hi - self.w_lo);
        let mut w = self.w_lo;
        while w < self.w_hi
            invariant
                cols_ok(*c, sv), keys_ok(sv), all_sel(*nix, n_key(sv), n_n(sv)), n == c.nc,
                rin@.len() == n_n(sv), forall|m: int| 0 <= m < n_n(sv) ==> #[trigger] rin@[m] == in_region(sv, ps, m),
                self.w_lo <= w <= self.w_hi, 64 * self.w_hi <= n + 63, out@.len() == w - self.w_lo,
                forall|r: int| 64 * self.w_lo <= r < 64 * w && r < n ==>
                    #[trigger] bit(out@[r / 64 - self.w_lo], (r % 64) as u64) == cust_want(sv, ps)[r],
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
                    cols_ok(*c, sv), keys_ok(sv), all_sel(*nix, n_key(sv), n_n(sv)), n == c.nc,
                    rin@.len() == n_n(sv), forall|q: int| 0 <= q < n_n(sv) ==> #[trigger] rin@[q] == in_region(sv, ps, q),
                    lo == 64 * w, lo <= r <= hi <= n, hi <= lo + 64,
                    forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (lo + u < r && cust_in(sv, ps, lo + u)),
                decreases hi - r,
            {
                let b = cust_test(c, nix, rin, r, Ghost(sv), Ghost(ps));
                let x: u64 = if b { 1 } else { 0 };
                let t = (r - lo) as u64;
                let ghost m0 = m;
                m = m | (x << t);
                proof {
                    assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (lo + u < r + 1 && cust_in(sv, ps, lo + u)) by {
                        lemma_bit_set(m0, x, t, u);
                    }
                }
                r = r + 1;
            }
            let ghost out0 = out@;
            out.push(m);
            proof {
                assert forall|r: int| 64 * self.w_lo <= r < 64 * (w + 1) && r < n implies
                    #[trigger] bit(out@[r / 64 - self.w_lo], (r % 64) as u64) == cust_want(sv, ps)[r] by {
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

/// Words `w_lo..w_hi` of the orders selection: dated inside the window, customer in region `$2`.
pub struct OrdSelTask {
    pub c: Cols,
    pub cs: Arc<CSet>,
    pub kf: Arc<Box<[u64; CW]>>,
    pub kfon: bool,
    pub w_lo: usize,
    pub w_hi: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

/// The orders selection of row `r`, its key passing the semi-join filter `kf` when `kfon` (tested first: it is the
/// cheapest test and rejects the most rows when on).
#[inline]
pub fn ord_test(c: &Cols, cs: &CSet, kf: &[u64; CW], kfon: bool, r: usize, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (b: bool)
    requires cols_ok(*c, sv), keys_ok(sv), cset_ok(*cs, sv, ps), r < c.no,
    ensures b == dsel(sv, ps, kf@, kfon, r as int),
    no_unwind
{
    if kfon {
        let k = c.o_key[r];
        let x = (k as u64).wrapping_mul(HMUL);
        proof { lemma_key_group(k, x); }
        let g = x >> CSHIFT;
        let w = kf[(g >> 6) as usize];
        proof { assert((w >> (g & 63)) & 1 <= 1) by (bit_vector); }
        if (w >> (g & 63)) & 1 != 1 {
            proof { assert(!word_bit(kf@, khash(o_key(sv)[r as int]))); }
            return false;
        }
        proof { assert(word_bit(kf@, khash(o_key(sv)[r as int]))); }
    }
    let d = c.o_date[r];
    if !(9131 <= d && d <= 9861) {
        return false;
    }
    let b = cset_has(cs, c.o_cust[r], Ghost(sv), Ghost(ps));
    proof {
        if b {
            let x = choose|x: int| 0 <= x < n_c(sv) && c_key(sv)[x] as int == o_cust(sv)[r as int] as int && #[trigger] cust_in(sv, ps, x);
            assert(c_key(sv)[x] == o_cust(sv)[r as int]);
        } else {
            assert forall|x: int| 0 <= x < n_c(sv) && c_key(sv)[x] == o_cust(sv)[r as int] implies !#[trigger] cust_in(sv, ps, x) by {
                if cust_in(sv, ps, x) {
                    assert(c_key(sv)[x] as int == o_cust(sv)[r as int] as int);
                }
            }
        }
    }
    b
}

impl WorkerTask for OrdSelTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@) && keys_ok(self.sv@)
        &&& cset_ok(*self.cs, self.sv@, self.ps@)
        &&& self.w_lo <= self.w_hi && 64 * self.w_hi <= self.c.no + 63
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        words_ok(out@, ord_want(self.sv@, self.ps@, (**self.kf)@, self.kfon), self.c.no as int, self.w_lo as int, self.w_hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.w_lo as u64, self.w_hi as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let c = &self.c;
        let cs: &CSet = &*self.cs;
        let kf: &[u64; CW] = &**self.kf;
        let kfon = self.kfon;
        let ghost (sv, ps) = (self.sv@, self.ps@);
        let ghost want = ord_want(sv, ps, kf@, kfon);
        let n = c.no;
        let mut out: Vec<u64> = Vec::with_capacity(self.w_hi - self.w_lo);
        let mut w = self.w_lo;
        while w < self.w_hi
            invariant
                cols_ok(*c, sv), keys_ok(sv), cset_ok(*cs, sv, ps), n == c.no,
                self.w_lo <= w <= self.w_hi, 64 * self.w_hi <= n + 63, out@.len() == w - self.w_lo,
                kf@ == (**self.kf)@, kfon == self.kfon, want == ord_want(sv, ps, kf@, kfon),
                forall|r: int| 64 * self.w_lo <= r < 64 * w && r < n ==>
                    #[trigger] bit(out@[r / 64 - self.w_lo], (r % 64) as u64) == want[r],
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
                    cols_ok(*c, sv), keys_ok(sv), cset_ok(*cs, sv, ps), n == c.no,
                    lo == 64 * w, lo <= r <= hi <= n, hi <= lo + 64,
                    forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (lo + u < r && dsel(sv, ps, kf@, kfon, lo + u)),
                decreases hi - r,
            {
                let b = ord_test(c, cs, kf, kfon, r, Ghost(sv), Ghost(ps));
                let x: u64 = if b { 1 } else { 0 };
                let t = (r - lo) as u64;
                let ghost m0 = m;
                m = m | (x << t);
                proof {
                    assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (lo + u < r + 1 && dsel(sv, ps, kf@, kfon, lo + u)) by {
                        lemma_bit_set(m0, x, t, u);
                    }
                }
                r = r + 1;
            }
            let ghost out0 = out@;
            out.push(m);
            proof {
                assert forall|r: int| 64 * self.w_lo <= r < 64 * (w + 1) && r < n implies
                    #[trigger] bit(out@[r / 64 - self.w_lo], (r % 64) as u64) == want[r] by {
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

/// The region test of every customer row, in `workers` tasks.
pub fn cust_bits(c: &Cols, nix: Arc<KeyIndex>, rin: Arc<Vec<bool>>, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<Vec<u64>, WorkerFailure>)
    requires
        cols_ok(*c, sv), keys_ok(sv), all_sel(*nix, n_key(sv), n_n(sv)), 1 <= workers <= MAX_WORKERS,
        (*rin)@.len() == n_n(sv), forall|n: int| 0 <= n < n_n(sv) ==> #[trigger] (*rin)@[n] == in_region(sv, ps, n),
    ensures r matches Ok(bits) ==> 64 * bits@.len() >= n_c(sv)
        && forall|x: int| 0 <= x < n_c(sv) ==> #[trigger] word_bit(bits@, x) == cust_in(sv, ps, x),
{
    let n = c.nc;
    let nw = n / 64 + if n % 64 != 0 { 1 } else { 0 };
    let mut tasks: Vec<CustSelTask> = Vec::new();
    let mut w_lo: usize = 0;
    let mut k: usize = 0;
    while k < workers
        invariant
            cols_ok(*c, sv), keys_ok(sv), all_sel(*nix, n_key(sv), n_n(sv)), n == c.nc, 1 <= workers <= MAX_WORKERS, k <= workers,
            (*rin)@.len() == n_n(sv), forall|q: int| 0 <= q < n_n(sv) ==> #[trigger] (*rin)@[q] == in_region(sv, ps, q),
            nw == n / 64 + if n % 64 != 0 { 1int } else { 0int },
            tasks@.len() == k, w_lo == split_at(nw as int, workers as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && tasks@[t].c == *c && tasks@[t].sv@ == sv && tasks@[t].ps@ == ps
                && tasks@[t].w_lo == split_at(nw as int, workers as int, t)
                && tasks@[t].w_hi == split_at(nw as int, workers as int, t + 1),
        decreases workers - k,
    {
        proof { lemma_split(nw as int, workers as int, k as int); }
        let w_hi = w_lo + nw / workers + if k < nw % workers { 1 } else { 0 };
        tasks.push(CustSelTask { c: *c, nix: nix.clone(), rin: rin.clone(), w_lo, w_hi, sv: Ghost(sv), ps: Ghost(ps) });
        w_lo = w_hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|u: int| 0 <= u < workers implies words_ok(#[trigger] outs@[u]@, cust_want(sv, ps), n as int,
            split_at(nw as int, workers as int, u), split_at(nw as int, workers as int, u + 1)) by {
            assert(tasks0[u].post(outs@[u]));
        }
    }
    let bits = concat_words(outs, n, nw, workers, Ghost(cust_want(sv, ps)));
    Ok(bits)
}

/// The orders selection of every orders row, in `workers` tasks.
pub fn ord_bits(c: &Cols, cs: Arc<CSet>, kf: Arc<Box<[u64; CW]>>, kfon: bool, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<Vec<u64>, WorkerFailure>)
    requires
        cols_ok(*c, sv), keys_ok(sv), cset_ok(*cs, sv, ps), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(bits) ==> 64 * bits@.len() >= n_o(sv)
        && forall|x: int| 0 <= x < n_o(sv) ==> #[trigger] word_bit(bits@, x) == dsel(sv, ps, (**kf)@, kfon, x),
{
    let n = c.no;
    let nw = n / 64 + if n % 64 != 0 { 1 } else { 0 };
    let mut tasks: Vec<OrdSelTask> = Vec::new();
    let mut w_lo: usize = 0;
    let mut k: usize = 0;
    while k < workers
        invariant
            cols_ok(*c, sv), keys_ok(sv), cset_ok(*cs, sv, ps), n == c.no,
            1 <= workers <= MAX_WORKERS, k <= workers,
            nw == n / 64 + if n % 64 != 0 { 1int } else { 0int },
            tasks@.len() == k, w_lo == split_at(nw as int, workers as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && tasks@[t].c == *c && tasks@[t].sv@ == sv && tasks@[t].ps@ == ps
                && (**tasks@[t].kf)@ == (**kf)@ && tasks@[t].kfon == kfon
                && tasks@[t].w_lo == split_at(nw as int, workers as int, t)
                && tasks@[t].w_hi == split_at(nw as int, workers as int, t + 1),
        decreases workers - k,
    {
        proof { lemma_split(nw as int, workers as int, k as int); }
        let w_hi = w_lo + nw / workers + if k < nw % workers { 1 } else { 0 };
        tasks.push(OrdSelTask { c: *c, cs: cs.clone(), kf: kf.clone(), kfon, w_lo, w_hi, sv: Ghost(sv), ps: Ghost(ps) });
        w_lo = w_hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|u: int| 0 <= u < workers implies words_ok(#[trigger] outs@[u]@, ord_want(sv, ps, (**kf)@, kfon), n as int,
            split_at(nw as int, workers as int, u), split_at(nw as int, workers as int, u + 1)) by {
            assert(tasks0[u].post(outs@[u]));
        }
    }
    let bits = concat_words(outs, n, nw, workers, Ghost(ord_want(sv, ps, (**kf)@, kfon)));
    Ok(bits)
}

} // verus!
