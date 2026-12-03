//! The clustered path: lineitem rows that meet their orders in orders-row order (a merge of the lineitem key
//! sequence with the orders rows). Each task scans a range of lineitem rows; at every key change it walks forward in
//! the orders rows to the first row whose key is not below the new key (orders without lineitems are skipped) and
//! checks that the keys are equal. Customers are tested through a `CustSet`: the positional bitmap when
//! `c_custkey` is positional, else a hash map of the keys of the customers of segment `$1`. The tasks produce the
//! same per-order runs as the block scan (`ScanOut`), so their combination is `combine`. A failed check (a key not
//! found by the walk, a customer probe without an answer) makes the task report `ok = false`; the caller then takes
//! the general path.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::tables::*;
use crate::agent::normal_form::*;
use crate::agent::runs::*;
use crate::agent::scan::*;
use crate::agent::scan_parts::*;
use crate::agent::topk::*;
use crate::agent::common::keymap::*;
use crate::agent::custrange::*;
use crate::agent::common::bits::*;
use crate::agent::common::tz::{tz64, tz_table_array};

verus! {

/// The customers of segment `$1`, as a membership test on `c_custkey`.
pub enum CustSet {
    /// `c_custkey[r] == base + r`; bit `r` is row `r`'s segment test.
    Positional { bits: Arc<Vec<u64>>, base: i64, nc: usize },
    /// The keys of the customer rows of the segment (`cust_sel`).
    Hashed { tabs: Vec<Vec<(i64, usize)>>, filts: Vec<Vec<u64>>, sh: KmShape },
    /// Every key is in `kmin .. kmin + nr`; bit `x` is set when a customer of the segment has key `kmin + x`.
    Range { bits: Vec<u64>, kmin: i64, nr: usize },
    /// The keys of the customer rows of the other segments (`cust_nsel`): the smaller map when the segment holds most
    /// customers. A key absent from it is in the segment, because every `o_custkey` is a customer's key.
    Unseg { tabs: Vec<Vec<(i64, usize)>>, filts: Vec<Vec<u64>>, sh: KmShape },
}

/// Customer row `r` has segment `seg`.
pub open spec fn cust_sel(sv: StoresView, seg: Seq<u8>) -> spec_fn(int) -> bool {
    |r: int| cseg(sv, r) == seg
}

pub open spec fn cust_nsel(sv: StoresView, seg: Seq<u8>) -> spec_fn(int) -> bool {
    |r: int| cseg(sv, r) != seg
}

pub open spec fn cs_ok(cs: CustSet, sv: StoresView, seg: Seq<u8>) -> bool {
    match cs {
        CustSet::Positional { bits, base, nc } => cust_bits_ok(bits@, sv, seg, base as int, nc as int),
        CustSet::Hashed { tabs, filts, sh } => km_ok(tabs@, filts@, sh, ck(sv), cust_sel(sv, seg)) && ck(sv).len() == n_c(sv),
        CustSet::Range { bits, kmin, nr } => range_ok(bits@, sv, seg, kmin as int, nr as int),
        CustSet::Unseg { tabs, filts, sh } => km_ok(tabs@, filts@, sh, ck(sv), cust_nsel(sv, seg)) && ck(sv).len() == n_c(sv)
            && keys_unique(ck(sv)),
    }
}

/// `cust_ok` of `key`, or `None` when the hash probe gives no answer.
#[inline(always)]
pub fn cs_lookup(cs: &CustSet, key: i64, Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>) -> (r: Option<bool>)
    requires cs_ok(*cs, sv, seg), cust_of(sv, key),
    ensures r matches Some(b) ==> b == cust_ok(sv, seg, key as int),
    no_unwind
{
    match cs {
        CustSet::Positional { bits, base, nc } => {
            let b: &Vec<u64> = &**bits;
            Some(cust_bit(b, *base, *nc, key, Ghost(sv), Ghost(seg)))
        },
        CustSet::Range { bits, kmin, nr } => {
            let d: i128 = key as i128 - *kmin as i128;
            if 0 <= d && d < *nr as i128 {
                let x = d as usize;
                assert(x / 64 < bits@.len()) by (nonlinear_arith) requires x < *nr, *nr <= 64 * bits@.len();
                let b = (bits[x / 64] >> ((x % 64) as u64)) & 1 == 1;
                proof {
                    assert(word_bit(bits@, x as int) == b);
                    assert(word_bit(bits@, x as int) == seg_key_in(sv, seg, 0, n_c(sv), *kmin as int + x));
                    lemma_ski_all(sv, seg, key as int);
                }
                Some(b)
            } else {
                proof {
                    if cust_ok(sv, seg, key as int) {
                        let r = choose|r: int| 0 <= r < n_c(sv) && ck(sv)[r] as int == key as int && #[trigger] cseg(sv, r) == seg;
                        assert(*kmin as int <= ck(sv)[r] as int && (ck(sv)[r] as int) < *kmin as int + *nr as int);
                    }
                }
                Some(false)
            }
        },
        CustSet::Hashed { tabs, filts, sh } => {
            match km_find(tabs, filts, *sh, key, Ghost(ck(sv)), Ghost(cust_sel(sv, seg))) {
                Lookup::Found(row, _, _) => {
                    proof {
                        assert(cust_sel(sv, seg)(row as int));
                        assert(cseg(sv, row as int) == seg);
                    }
                    Some(true)
                },
                Lookup::Absent => {
                    proof {
                        if cust_ok(sv, seg, key as int) {
                            let r = choose|r: int| 0 <= r < n_c(sv) && ck(sv)[r] as int == key as int && #[trigger] cseg(sv, r) == seg;
                            assert(!cust_sel(sv, seg)(r));
                        }
                    }
                    Some(false)
                },
                Lookup::Unknown => None,
            }
        },
        CustSet::Unseg { tabs, filts, sh } => {
            match km_find(tabs, filts, *sh, key, Ghost(ck(sv)), Ghost(cust_nsel(sv, seg))) {
                Lookup::Found(row, _, _) => {
                    proof {
                        assert(cust_nsel(sv, seg)(row as int));
                        if cust_ok(sv, seg, key as int) {
                            let r = choose|r: int| 0 <= r < n_c(sv) && ck(sv)[r] as int == key as int && #[trigger] cseg(sv, r) == seg;
                            assert(ck(sv)[r] == ck(sv)[row as int]);
                            assert(r == row as int);
                        }
                    }
                    Some(false)
                },
                Lookup::Absent => {
                    proof {
                        let r = choose|r: int| 0 <= r < n_c(sv) && ck(sv)[r] == key;
                        assert(!cust_nsel(sv, seg)(r));
                        assert(cseg(sv, r) == seg);
                    }
                    Some(true)
                },
                Lookup::Unknown => None,
            }
        },
    }
}

/// 65 evenly spaced keys of the column never decrease: a cheap sign that the rows may be in key order (a heuristic that
/// only decides whether the walk is worth trying; every path checks what it relies on).
pub fn looks_sorted(keys: &'static [i64], n: usize) -> (b: bool)
    requires keys@.len() == n,
{
    if n < 2 {
        return true;
    }
    let step = n / 64 + 1;
    assert(n / 64 + 1 <= n) by (nonlinear_arith) requires n >= 2;
    let mut i: usize = 0;
    let mut prev = keys[0];
    while i < n - step
        invariant keys@.len() == n, step >= 1, step <= n, i < n,
        decreases n - i,
    {
        i = i + step;
        let k = keys[i];
        if k < prev {
            return false;
        }
        prev = k;
    }
    true
}

/// The orders row of key `k` by binary search (keys ascending), or `None`.
pub fn find_sorted(keys: &'static [i64], n: usize, k: i64) -> (r: Option<usize>)
    requires keys@.len() == n,
    ensures r matches Some(x) ==> x < n && keys@[x as int] == k,
    no_unwind
{
    let mut a: usize = 0;
    let mut b: usize = n;
    while a < b
        invariant a <= b <= n, keys@.len() == n,
        decreases b - a,
    {
        let m = a + (b - a) / 2;
        if keys[m] < k { a = m + 1; } else { b = m; }
    }
    if a < n && keys[a] == k { Some(a) } else { None }
}

/// The segment test of order `m`'s customer, cached for the last order asked.
#[inline(always)]
fn walk_cust(c: ScanCols, cs: &CustSet, cache: &mut CustCache, m: usize, Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>,
    Ghost(dl): Ghost<int>) -> (r: Option<bool>)
    requires scan_cols_ok(c, sv, seg, dl), cs_ok(*cs, sv, seg), cache_ok(*old(cache), sv, seg), m < c.no, (m as int) < usize::MAX,
    ensures r matches Some(b) ==> b == cust_ok(sv, seg, oc(sv)[m as int] as int), cache_ok(*final(cache), sv, seg),
    no_unwind
{
    if cache.j != m {
        proof { assert(cust_of(sv, oc(sv)[m as int])); }
        match cs_lookup(cs, c.ocust[m], Ghost(sv), Ghost(seg)) {
            Some(b) => {
                cache.j = m;
                cache.ok = b;
            },
            None => { return None; },
        }
    }
    Some(cache.ok)
}

/// Some orders row with key `k` is dated on or after `$2`.
pub open spec fn key_undated(sv: StoresView, dl: int, k: i64) -> bool {
    exists|m: int| 0 <= m < n_o(sv) && ok(sv)[m] == k && (od(sv)[m] as int) >= dl
}

/// Row `i` hits no order: it ships on or before `$2`, or its order is dated on or after `$2`.
pub open spec fn no_hit(sv: StoresView, dl: int, i: int) -> bool {
    (ls(sv)[i] as int) <= dl || key_undated(sv, dl, lk(sv)[i])
}

/// Rows `q..q2` hit no order: every per-order quantity is unchanged.
pub proof fn lemma_skip_rows(sv: StoresView, seg: Seq<u8>, dl: int, lo: int, q: int, q2: int)
    requires lo <= q <= q2, keys_unique(ok(sv)), forall|i: int| q <= i < q2 ==> #[trigger] no_hit(sv, dl, i),
    ensures
        forall|j: int| 0 <= j < n_o(sv) ==> #[trigger] order_sum(sv, seg, dl, j, lo, q2) == order_sum(sv, seg, dl, j, lo, q),
        forall|j: int| 0 <= j < n_o(sv) ==> #[trigger] order_count(sv, seg, dl, j, lo, q2) == order_count(sv, seg, dl, j, lo, q),
        forall|j: int| 0 <= j < n_o(sv) ==> #[trigger] order_abs(sv, seg, dl, j, lo, q2) == order_abs(sv, seg, dl, j, lo, q),
    decreases q2 - q,
{
    if q2 > q {
        lemma_skip_rows(sv, seg, dl, lo, q, q2 - 1);
        let i = q2 - 1;
        assert(no_hit(sv, dl, i));
        assert forall|j: int| 0 <= j < n_o(sv) implies !#[trigger] line_hit(sv, seg, dl, i, j) by {
            if line_hit(sv, seg, dl, i, j) && (ls(sv)[i] as int) > dl {
                let m = choose|m: int| 0 <= m < n_o(sv) && ok(sv)[m] == lk(sv)[i] && (od(sv)[m] as int) >= dl;
                assert(ok(sv)[m] == ok(sv)[j]);
            }
        }
        assert forall|j: int| 0 <= j < n_o(sv) implies #[trigger] order_sum(sv, seg, dl, j, lo, q2) == order_sum(sv, seg, dl, j, lo, q) by {
            assert(!line_hit(sv, seg, dl, i, j));
            assert(order_sum(sv, seg, dl, j, lo, q2) == order_sum(sv, seg, dl, j, lo, q2 - 1));
        }
        assert forall|j: int| 0 <= j < n_o(sv) implies #[trigger] order_count(sv, seg, dl, j, lo, q2) == order_count(sv, seg, dl, j, lo, q) by {
            assert(!line_hit(sv, seg, dl, i, j));
            assert(order_count(sv, seg, dl, j, lo, q2) == order_count(sv, seg, dl, j, lo, q2 - 1));
        }
        assert forall|j: int| 0 <= j < n_o(sv) implies #[trigger] order_abs(sv, seg, dl, j, lo, q2) == order_abs(sv, seg, dl, j, lo, q) by {
            assert(!line_hit(sv, seg, dl, i, j));
            assert(order_abs(sv, seg, dl, j, lo, q2) == order_abs(sv, seg, dl, j, lo, q2 - 1));
        }
    }
}

/// The accumulator survives rows that hit no order.
pub proof fn lemma_runs_skip(r: Runs, sv: StoresView, seg: Seq<u8>, dl: int, lo: int, q: int, q2: int, jnow: int, cap: int)
    requires
        runs_inv(r, sv, seg, dl, lo, q, jnow, cap),
        q <= q2, q2 - lo <= cap, keys_unique(ok(sv)),
        forall|i: int| q <= i < q2 ==> #[trigger] no_hit(sv, dl, i),
    ensures runs_inv(r, sv, seg, dl, lo, q2, jnow, cap),
{
    lemma_skip_rows(sv, seg, dl, lo, q, q2);
    assert forall|j: int| 0 <= j < n_o(sv) && #[trigger] order_count(sv, seg, dl, j, lo, q2) > 0 implies
        (exists|t: int| 0 <= t < r.n && r.rj@[t] == j) || (r.open && j == r.cur_j) by {
        assert(order_count(sv, seg, dl, j, lo, q) > 0);
    }
    assert forall|t: int| 0 <= t < r.n implies #[trigger] r.rsum@[t] as int == order_sum(sv, seg, dl, r.rj@[t] as int, lo, q2)
        && order_count(sv, seg, dl, r.rj@[t] as int, lo, q2) > 0 by {
        assert(r.rsum@[t] as int == order_sum(sv, seg, dl, r.rj@[t] as int, lo, q));
    }
    assert(mass_bounded(sv, seg, dl, lo, q2)) by {
        assert forall|j: int| 0 <= j < n_o(sv) implies
            #[trigger] order_abs(sv, seg, dl, j, lo, q2) <= order_count(sv, seg, dl, j, lo, q2) * (VMAX as int) by {
            assert(order_abs(sv, seg, dl, j, lo, q) <= order_count(sv, seg, dl, j, lo, q) * (VMAX as int));
        }
    }
}

/// The orders row of key `k` at or after row `j`, walking forward while the keys are below `k`.
fn walk_to(okey: &'static [i64], no: usize, j: usize, k: i64) -> (r: Option<usize>)
    requires okey@.len() == no, j < no,
    ensures r matches Some(m) ==> j <= m < no && okey@[m as int] == k,
    no_unwind
{
    if okey[j] == k {
        return Some(j);
    }
    let mut m = j + 1;
    while m < no && okey[m] < k
        invariant okey@.len() == no, j < m,
        decreases no - m,
    {
        m = m + 1;
    }
    if m < no && okey[m] == k { Some(m) } else { None }
}

/// Bits `pos..t` set.
fn range_mask(pos: u64, t: u64) -> (m: u64)
    requires pos < 64, pos <= t <= 64,
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (pos <= u && u < t),
    no_unwind
{
    let all: u64 = 0xffff_ffff_ffff_ffffu64;
    if t == 64 {
        let m = all << pos;
        proof {
            assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (pos <= u && u < t) by {
                assert((pos < 64 && u < 64 && m == 0xffff_ffff_ffff_ffffu64 << pos) ==> (((m >> u) & 1u64 == 1u64) == (pos <= u))) by (bit_vector);
            }
        }
        m
    } else {
        let one_t: u64 = 1u64 << t;
        assert(one_t >= 1) by (bit_vector) requires one_t == 1u64 << t, t < 64;
        let m = (one_t - 1) & (all << pos);
        proof {
            assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (pos <= u && u < t) by {
                assert((pos < 64 && t < 64 && u < 64 && m == (sub(1u64 << t, 1u64) & (0xffff_ffff_ffff_ffffu64 << pos))) ==>
                    (((m >> u) & 1u64 == 1u64) == (pos <= u && u < t))) by (bit_vector);
            }
        }
        m
    }
}

/// Rows `pos..t` of a block with no key change after `pos` and before `t` have the key of row `pos`.
proof fn lemma_same_run(kb: Seq<i64>, cm: u64, pos: int, t: int)
    requires
        kb.len() == 64, 0 <= pos <= t <= 64,
        forall|v: u64| v < 64 ==> #[trigger] bit(cm, v) == (kb[v as int] != key_before(kb, kb[0], v as int)),
        forall|v: u64| pos < v < t ==> !#[trigger] bit(cm, v),
    ensures forall|u: int| pos <= u < t ==> #[trigger] kb[u] == kb[pos],
    decreases t - pos,
{
    if t > pos + 1 {
        lemma_same_run(kb, cm, pos, t - 1);
        let v = (t - 1) as u64;
        assert(!bit(cm, v));
        assert(kb[t - 1] == kb[t - 2]);
    }
}

/// The dated mask of a block (rows `kb`, key changes `cm` relative to the previous row, the walk at orders row `j`):
/// a clear bit means the row's order is dated on or after `$2`. `None` when the walk did not find a key.
fn dated_mask(c: ScanCols, kb: &[i64], cm: u64, j: usize, table: &[u8; 64], Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>,
    Ghost(dl): Ghost<int>) -> (r: Option<(u64, usize)>)
    requires
        scan_cols_ok(c, sv, seg, dl), kb@.len() == 64, j < c.no, table@.len() == 64,
        forall|v: u64| v < 64 ==> #[trigger] bit(cm, v) == (kb@[v as int] != key_before(kb@, kb@[0], v as int)),
    ensures
        r matches Some((om, m)) ==> j <= m < c.no
            && forall|u: u64| u < 64 && !#[trigger] bit(om, u) ==> key_undated(sv, dl, kb@[u as int]),
    no_unwind
{
    // the block's first key may lie far ahead (after skipped blocks): a galloping search
    let mut m = match find_from(c.okey, c.no, j, kb[0]) {
        Some(x) => x,
        None => { return None; },
    };
    let mut om: u64 = 0;
    let mut pos: u64 = 0;
    let mut y = cm;
    proof {
        assert(!bit(cm, 0u64));
        assert forall|u: u64| u < 64 implies #[trigger] bit(y, u) == (bit(cm, u) && u > pos) by {}
    }
    while y != 0
        invariant
            scan_cols_ok(c, sv, seg, dl), kb@.len() == 64, table@.len() == 64,
            forall|v: u64| v < 64 ==> #[trigger] bit(cm, v) == (kb@[v as int] != key_before(kb@, kb@[0], v as int)),
            pos < 64, j <= m < c.no, ok(sv)[m as int] == kb@[pos as int],
            forall|u: u64| u < 64 ==> #[trigger] bit(y, u) == (bit(cm, u) && u > pos),
            forall|u: u64| u < pos && !#[trigger] bit(om, u) ==> key_undated(sv, dl, kb@[u as int]),
        decreases 64 - pos,
    {
        let t = tz64(y, table);
        proof {
            lemma_first_bit(y);
            assert(bit(y, t as u64));
            assert forall|v: u64| pos < v < t implies !#[trigger] bit(cm, v) by {
                assert(!bit(y, v));
            }
            lemma_same_run(kb@, cm, pos as int, t as int);
        }
        let ghost y0 = y;
        y = y & (y - 1);
        proof {
            assert(y0 - 1 == sub(y0, 1));
            assert forall|u: u64| u < 64 implies #[trigger] bit(y, u) == (bit(cm, u) && u > t) by {
                lemma_clear_lowest(y0, t as u64, u);
                if pos < u < t {
                    assert(!bit(y0, u));
                }
            }
        }
        let ghost om0 = om;
        if c.odate[m] < c.dl {
            let rm = range_mask(pos, t as u64);
            om = om | rm;
            proof {
                assert forall|u: u64| u < t && !#[trigger] bit(om, u) implies key_undated(sv, dl, kb@[u as int]) by {
                    lemma_bit_or(om0, rm, u);
                }
            }
        } else {
            proof {
                assert forall|u: u64| u < t && !#[trigger] bit(om, u) implies key_undated(sv, dl, kb@[u as int]) by {
                    if u >= pos {
                        assert(kb@[u as int] == kb@[pos as int]);
                        assert(ok(sv)[m as int] == kb@[u as int] && (od(sv)[m as int] as int) >= dl);
                    }
                }
            }
        }
        m = match walk_to(c.okey, c.no, m, kb[t as usize]) {
            Some(x) => x,
            None => { return None; },
        };
        pos = t as u64;
    }
    proof {
        assert forall|v: u64| pos < v < 64 implies !#[trigger] bit(cm, v) by {
            assert(!bit(y, v)) by { lemma_bit_zero(v); }
        }
        lemma_same_run(kb@, cm, pos as int, 64);
    }
    let ghost om0 = om;
    if c.odate[m] < c.dl {
        let rm = range_mask(pos, 64);
        om = om | rm;
        proof {
            assert forall|u: u64| u < 64 && !#[trigger] bit(om, u) implies key_undated(sv, dl, kb@[u as int]) by {
                lemma_bit_or(om0, rm, u);
            }
        }
    } else {
        proof {
            assert forall|u: u64| u < 64 && !#[trigger] bit(om, u) implies key_undated(sv, dl, kb@[u as int]) by {
                if u >= pos {
                    assert(kb@[u as int] == kb@[pos as int]);
                    assert(ok(sv)[m as int] == kb@[u as int] && (od(sv)[m as int] as int) >= dl);
                }
            }
        }
    }
    Some((om, m))
}

/// `bit(a | b, u)` is either bit.
proof fn lemma_bit_or(a: u64, b: u64, u: u64)
    requires u < 64,
    ensures bit(a | b, u) == (bit(a, u) || bit(b, u)),
{
    assert(u < 64 ==> ((((a | b) >> u) & 1u64 == 1u64) == (((a >> u) & 1u64 == 1u64) || ((b >> u) & 1u64 == 1u64)))) by (bit_vector);
}

/// The walk's state after rows `lo..q`: the accumulator, and the current orders row `j`.
pub open spec fn walk_state(runs: Runs, sv: StoresView, seg: Seq<u8>, dl: int, lo: int, q: int, j: int, cap: int) -> bool {
    &&& runs_inv(runs, sv, seg, dl, lo, q, j, cap)
    &&& 0 <= j < n_o(sv)
}

/// One candidate row `q` (shipped after `$2`): find its order (the current one, or the next orders row with key
/// `lkey[q]`), and add its value when the order qualifies.
#[inline(always)]
fn walk_cand(c: ScanCols, cs: &CustSet, runs: &mut Runs, cache: &mut CustCache, q: usize, j: usize,
    Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>, Ghost(dl): Ghost<int>, Ghost(lo): Ghost<int>, Ghost(cap): Ghost<int>)
    -> (r: Option<usize>)
    requires
        scan_cols_ok(c, sv, seg, dl), cs_ok(*cs, sv, seg),
        walk_state(*old(runs), sv, seg, dl, lo, q as int, j as int, cap),
        cache_ok(*old(cache), sv, seg),
        0 <= lo, q < c.nl, q + 1 - lo <= cap,
    ensures
        r matches Some(j2) ==> j <= j2 && walk_state(*final(runs), sv, seg, dl, lo, q + 1, j2 as int, cap)
            && cache_ok(*final(cache), sv, seg),
    no_unwind
{
    let k = c.lkey[q];
    let m = match walk_to(c.okey, c.no, j, k) {
        Some(x) => x,
        None => { return None; },
    };
    assert(maps_to(sv, q as int, m as int));
    if c.odate[m] < c.dl && c.lship[q] > c.dl {
        let cok = match walk_cust(c, cs, cache, m, Ghost(sv), Ghost(seg), Ghost(dl)) {
            Some(b) => b,
            None => { return None; },
        };
        if cok {
            let v = match row_value(c, q, Ghost(sv), Ghost(seg), Ghost(dl)) {
                Some(v) => v,
                None => { return None; }
            };
            assert(line_hit(sv, seg, dl, q as int, m as int));
            runs_hit(runs, m, v, Ghost(sv), Ghost(seg), Ghost(dl), Ghost(lo), Ghost(q as int), Ghost(j as int), Ghost(cap));
            return Some(m);
        }
    }
    proof {
        assert(!line_hit(sv, seg, dl, q as int, m as int));
        let mf = |i: int| m as int;
        lemma_runs_misses(*old(runs), sv, seg, dl, lo, q as int, q as int + 1, j as int, m as int, cap, mf);
    }
    Some(m)
}

/// One task of the walk: lineitem rows `lo..hi`; the task allocates the top 10 of its interior runs.
pub struct WalkTask {
    pub cols: ScanCols,
    pub cs: Arc<CustSet>,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
    pub seg: Ghost<Seq<u8>>,
    pub dl: Ghost<int>,
}

impl WorkerTask for WalkTask {
    type Output = ScanOut;

    open spec fn pre(&self) -> bool {
        &&& scan_cols_ok(self.cols, self.sv@, self.seg@, self.dl@)
        &&& cs_ok(*self.cs, self.sv@, self.seg@)
        &&& self.lo <= self.hi <= self.cols.nl
    }

    open spec fn post(&self, out: ScanOut) -> bool {
        out.ok ==> scan_out_ok(out, self.sv@, self.seg@, self.dl@, self.lo as int, self.hi as int) && ltop_ok(out, self.sv@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: ScanOut) {
        let c = self.cols;
        let lo = self.lo;
        let hi = self.hi;
        let ghost (sv, seg, dl) = (self.sv@, self.seg@, self.dl@);
        let ghost cap: int = hi - lo;
        let cs: &CustSet = &*self.cs;
        let top = FixTop { ti: vec![0usize; 10], ts: vec![0i128; 10], td: vec![0i32; 10], to: vec![0usize; 10], k: 0 };
        let mut runs = Runs {
            rj: Ghost(Seq::empty()), rsum: Ghost(Seq::empty()), fj: 0, fs: 0, top, odate: c.odate,
            n: 0, open: false, cur_j: 0, cur_sum: 0, hits: Ghost(0),
        };
        proof {
            lemma_runs_empty(runs, sv, seg, dl, lo as int, 0, cap);
        }
        if lo == hi {
            return scan_finish(runs, Ghost(sv), Ghost(seg), Ghost(dl), Ghost(lo as int), Ghost(hi as int), Ghost(0), Ghost(cap));
        }
        let j0 = match find_sorted(c.okey, c.no, c.lkey[lo]) {
            Some(x) => x,
            None => { return scan_fail(runs); }
        };
        proof {
            lemma_runs_empty(runs, sv, seg, dl, lo as int, j0 as int, cap);
        }
        let mut j = j0;
        let mut cache = CustCache { j: usize::MAX, ok: false };
        let table = tz_table_array();
        let mut b = lo;
        // the last block's orders were all dated on or after $2: the next block goes to the orders first (a run of
        // such blocks never reads its ship dates); otherwise its ship dates are tested first
        let mut oz = false;
        // blocks of 64 rows: only the rows shipped after $2 are looked at
        while hi - b >= 64
            invariant
                scan_cols_ok(c, sv, seg, dl), cs_ok(*cs, sv, seg), table@.len() == 64,
                walk_state(runs, sv, seg, dl, lo as int, b as int, j as int, cap),
                cache_ok(cache, sv, seg),
                lo <= b <= hi <= c.nl, cap == hi - lo,
            decreases hi - b,
        {
            if !oz && ships_none(c.lship, b, c.dl) {
                // every row ships on or before $2: only the ship dates are read
                proof {
                    assert forall|i: int| b <= i < b + 64 implies #[trigger] no_hit(sv, dl, i) by {}
                    lemma_runs_skip(runs, sv, seg, dl, lo as int, b as int, b + 64, j as int, cap);
                }
                b = b + 64;
            } else {
                let (_, kt) = c.lkey.split_at(b);
                let (kb, _) = kt.split_at(64);
                let (_, st) = c.lship.split_at(b);
                let (sb, _) = st.split_at(64);
                assert(kb@ =~= lk(sv).subrange(b as int, b + 64));
                assert(sb@ =~= ls(sv).subrange(b as int, b + 64));
                let cm = key_mask(kb, kb[0]);
                let (om, mj) = match dated_mask(c, kb, cm, j, &table, Ghost(sv), Ghost(seg), Ghost(dl)) {
                    Some(x) => x,
                    None => { return scan_fail(runs); },
                };
                // every order of the block dated on or after $2: the ship dates are not read
                oz = om == 0;
                let sm0: u64 = if oz { 0 } else { ship_mask(sb, c.dl) };
                let sm = om & sm0;
                proof {
                    assert forall|u: u64| u < 64 && !#[trigger] bit(sm, u) implies no_hit(sv, dl, b + u) by {
                        lemma_bit_and(om, sm0, u);
                        assert(kb@[u as int] == lk(sv)[b + u]);
                        assert(sb@[u as int] == ls(sv)[b + u]);
                        if oz {
                            lemma_bit_zero(u);
                            assert(!bit(om, u));
                        }
                    }
                }
                if oz {
                    // the walk goes on from the order of the block's last row (no galloping from far behind)
                    proof {
                        assert(!bit(sm, 0u64)) by { lemma_bit_and(om, sm0, 0u64); lemma_bit_zero(0u64); }
                        assert forall|i: int| b <= i < b + 64 implies #[trigger] no_hit(sv, dl, i) by {
                            let u = (i - b) as u64;
                            lemma_bit_and(om, sm0, u);
                            lemma_bit_zero(u);
                            assert(!bit(sm, u));
                        }
                        lemma_runs_skip(runs, sv, seg, dl, lo as int, b as int, b + 64, j as int, cap);
                    }
                    j = mj;
                    b = b + 64;
                } else {
                let mut y = sm;
                let ghost mut py: int = 0;
                while y != 0
                    invariant
                        scan_cols_ok(c, sv, seg, dl), cs_ok(*cs, sv, seg), table@.len() == 64,
                        0 <= py <= 64,
                        forall|u: u64| u < 64 ==> #[trigger] bit(y, u) == (bit(sm, u) && u >= py),
                        forall|u: u64| u < 64 && !#[trigger] bit(sm, u) ==> no_hit(sv, dl, b + u),
                        walk_state(runs, sv, seg, dl, lo as int, b + py, j as int, cap),
                        cache_ok(cache, sv, seg),
                        lo <= b, b + 64 <= hi, hi <= c.nl, cap == hi - lo,
                    decreases 64 - py,
                {
                    let t = tz64(y, &table);
                    proof {
                        lemma_first_bit(y);
                        assert(t as int >= py);
                    }
                    let ghost y0 = y;
                    y = y & (y - 1);
                    proof {
                        assert(y0 - 1 == sub(y0, 1));
                        assert forall|u: u64| u < 64 implies #[trigger] bit(y, u) == (bit(sm, u) && u >= t + 1) by {
                            lemma_clear_lowest(y0, t as u64, u);
                            if py <= u < t {
                                assert(!bit(y0, u));
                            }
                        }
                        assert forall|i: int| b + py <= i < b + t implies #[trigger] no_hit(sv, dl, i) by {
                            let u = (i - b) as u64;
                            assert(!bit(y0, u));
                            assert(!bit(sm, u));
                        }
                        lemma_runs_skip(runs, sv, seg, dl, lo as int, b + py, b + t, j as int, cap);
                    }
                    match walk_cand(c, cs, &mut runs, &mut cache, b + t as usize, j, Ghost(sv), Ghost(seg), Ghost(dl), Ghost(lo as int), Ghost(cap)) {
                        Some(j2) => { j = j2; },
                        None => { return scan_fail(runs); },
                    }
                    proof {
                        py = t as int + 1;
                    }
                }
                proof {
                    assert forall|i: int| b + py <= i < b + 64 implies #[trigger] no_hit(sv, dl, i) by {
                        let u = (i - b) as u64;
                        assert(!bit(y, u)) by { lemma_bit_zero(u); }
                        assert(!bit(sm, u));
                    }
                    lemma_runs_skip(runs, sv, seg, dl, lo as int, b + py, b + 64, j as int, cap);
                }
                b = b + 64;
                }
            }
        }
        while b < hi
            invariant
                scan_cols_ok(c, sv, seg, dl), cs_ok(*cs, sv, seg),
                walk_state(runs, sv, seg, dl, lo as int, b as int, j as int, cap),
                cache_ok(cache, sv, seg),
                lo <= b <= hi <= c.nl, cap == hi - lo,
            decreases hi - b,
        {
            if c.lship[b] > c.dl {
                match walk_cand(c, cs, &mut runs, &mut cache, b, j, Ghost(sv), Ghost(seg), Ghost(dl), Ghost(lo as int), Ghost(cap)) {
                    Some(j2) => { j = j2; },
                    None => { return scan_fail(runs); },
                }
            } else {
                proof {
                    assert(no_hit(sv, dl, b as int));
                    lemma_runs_skip(runs, sv, seg, dl, lo as int, b as int, b + 1, j as int, cap);
                }
            }
            b = b + 1;
        }
        scan_finish(runs, Ghost(sv), Ghost(seg), Ghost(dl), Ghost(lo as int), Ghost(hi as int), Ghost(j as int), Ghost(cap))
    }
}

} // verus!
