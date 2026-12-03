//! The flag index of the orders rows whose key passes a key filter, built in the call: `flag_find(k)` answers whether
//! the order of key `k` has a high priority (`1-URGENT`/`2-HIGH`), or proves that no order has key `k`, or (only for
//! a key that the filter does not pass) answers unknown.
//!
//! The filter (`Filter`) is a bit set over a mixed hash of the key (`hmix`, `fbit_of`), built by the caller from the
//! keys it will look up (or `full`: every key passes); its content is not part of any proof: a key it does not pass
//! is answered unknown, and the caller then builds the index again with the full filter.
//!
//! Build (`build_fidx`), with `nt` tasks over the row ranges `[split_at(t), split_at(t + 1))` of orders and
//! `np = 2^pbits` partitions (`PartFn`): by the top bits of the hash (`part_of`), or, when the keys are dense (their
//! range at most twice the rows, from the exact minimum and maximum), by the key's offset from the minimum:
//! 1. `CountTask` per range: the passing rows of each partition (`pc`);
//! 2. `ScatterTask` per range: each passing row as an entry `(key, flag)`, sorted by partition into exact buffers
//!    (`split_ok`: every entry is a key of orders with its order's priority flag, every passing row of the range is
//!    listed under its partition); the flag is computed here, so that nothing reads `orders` at random later;
//! 3. `BuildTask` per partition, all partitions in one `fork_join` (the pool runs at most the call's worker count of
//!    them at a time): the entries of all ranges in its table: hashed, an open-addressing table of key and state per
//!    slot (one cache line per lookup), with as many spare slots as entries so that every insertion ends (`occ_n`);
//!    direct, one state byte per key offset of the partition.
//! Each task allocates what it fills (counts, lists, entries, tables) itself, on the pool thread that runs it.
//!
//! Lookup: hashed, scan from the key's home slot to the key or an empty slot (`slot_ok`: an entry's slots from its
//! home are all occupied, so an empty slot proves absence); direct, read the key's state byte (0: no order). Every
//! passing orders row has an entry (`fidx_ok`), so a passing key without an entry is absent.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::common::bits::bit;
use crate::agent::tables::*;
use crate::agent::normal::{is_high, urgent, high2};
use crate::agent::sums::{has_key, key_row};
use crate::agent::scan::{Cols, cols_ok, prio_high, lemma_key_row};
use crate::agent::plan::{split_at, lemma_split};

verus! {

// ------------------------------------------------------------------------------------------------ hash, filter

/// The mixed hash of a key (xor-shift, multiply, xor-shift): every bit of the key reaches the top and low bits.
pub open spec fn hmix(k: i64) -> u64 {
    let x = k as u64;
    let y = x ^ (x >> 32u64);
    let z = y.wrapping_mul(0x9E3779B97F4A7C15u64);
    z ^ (z >> 29u64)
}

pub fn hmix_exec(k: i64) -> (h: u64)
    ensures h == hmix(k),
    no_unwind
{
    let x = k as u64;
    let y = x ^ (x >> 32u64);
    let z = y.wrapping_mul(0x9E3779B97F4A7C15u64);
    z ^ (z >> 29u64)
}

/// The filter bit of hash `h`: bits 20.. of the hash (the partition takes the top bits, the bucket the low bits).
pub open spec fn fbit_of(h: u64, fmask: u64) -> u64 {
    (h >> 20u64) & fmask
}

/// The second filter bit of hash `h` inside the word of the first: bits 50..55 of the hash (above every filter
/// index, below the partition bits).
pub open spec fn fbit2_of(h: u64) -> u64 {
    (h >> 50u64) & 63u64
}

pub fn fbit2_exec(h: u64) -> (s: u64)
    ensures s == fbit2_of(h), s < 64,
    no_unwind
{
    let s = (h >> 50) & 63;
    proof { assert(s < 64) by (bit_vector) requires s == (h >> 50u64) & 63u64; }
    s
}

/// A key filter: every key (`full`), or the keys whose two filter bits are set in `bits`.
pub struct Filter {
    pub full: bool,
    pub bits: Vec<u64>,
    pub fmask: u64,
}

pub open spec fn filter_ok(f: &Filter) -> bool {
    f.full || (f.fmask >> 6u64) < f.bits@.len()
}

/// Key `k` passes the filter: both of its bits are set.
pub open spec fn passes(f: &Filter, k: i64) -> bool {
    f.full || ((fbit_of(hmix(k), f.fmask) >> 6u64) < f.bits@.len()
        && bit(f.bits@[(fbit_of(hmix(k), f.fmask) >> 6u64) as int], fbit_of(hmix(k), f.fmask) & 63u64)
        && bit(f.bits@[(fbit_of(hmix(k), f.fmask) >> 6u64) as int], fbit2_of(hmix(k))))
}

/// Whether the key of hash `h` passes the filter.
pub fn passes_exec(f: &Filter, h: u64, Ghost(k): Ghost<i64>) -> (r: bool)
    requires h == hmix(k),
    ensures r == passes(f, k),
    no_unwind
{
    if f.full {
        return true;
    }
    let i = (h >> 20) & f.fmask;
    let wi = i >> 6;
    let sh = i & 63;
    let sh2 = (h >> 50) & 63;
    let nw = f.bits.len();
    proof {
        assert(sh < 64) by (bit_vector) requires sh == i & 63u64;
        assert(sh2 < 64) by (bit_vector) requires sh2 == (h >> 50u64) & 63u64;
        assert(i == fbit_of(hmix(k), f.fmask));
        assert(sh2 == fbit2_of(hmix(k)));
    }
    if wi >= nw as u64 {
        return false;
    }
    let w = f.bits[wi as usize];
    (w >> sh) & 1 == 1 && (w >> sh2) & 1 == 1
}

// ------------------------------------------------------------------------------------------------ partition

/// The partition of hash `h` among `2^pbits` partitions: its top `pbits` bits.
pub open spec fn part_of(h: u64, pbits: u64) -> int {
    if pbits == 0 { 0 } else { (h >> ((64 - pbits) as u64)) as int }
}

/// The number of partitions of `pbits` bits.
pub open spec fn pcount(pbits: u64) -> int {
    if pbits == 0 { 1 } else if pbits == 1 { 2 } else if pbits == 2 { 4 } else if pbits == 3 { 8 }
    else if pbits == 4 { 16 } else if pbits == 5 { 32 } else if pbits == 6 { 64 } else if pbits == 7 { 128 } else { 256 }
}

/// Most partition bits.
pub const MAX_PBITS: u64 = 8;

proof fn lemma_part_bound(h: u64, pbits: u64)
    requires pbits <= MAX_PBITS,
    ensures 0 <= part_of(h, pbits) < pcount(pbits),
{
    if pbits == 1 {
        assert((h >> 63u64) < 2) by (bit_vector);
    } else if pbits == 2 {
        assert((h >> 62u64) < 4) by (bit_vector);
    } else if pbits == 3 {
        assert((h >> 61u64) < 8) by (bit_vector);
    } else if pbits == 4 {
        assert((h >> 60u64) < 16) by (bit_vector);
    } else if pbits == 5 {
        assert((h >> 59u64) < 32) by (bit_vector);
    } else if pbits == 6 {
        assert((h >> 58u64) < 64) by (bit_vector);
    } else if pbits == 7 {
        assert((h >> 57u64) < 128) by (bit_vector);
    } else if pbits == 8 {
        assert((h >> 56u64) < 256) by (bit_vector);
    }
}

fn part_exec(h: u64, pbits: u64) -> (p: usize)
    requires pbits <= MAX_PBITS,
    ensures p as int == part_of(h, pbits), p < pcount(pbits),
    no_unwind
{
    proof { lemma_part_bound(h, pbits); }
    if pbits == 0 { 0 } else { (h >> (64 - pbits)) as usize }
}

/// How keys are partitioned: by the top `pbits` bits of the mixed hash, or (`direct`) by the key's offset from
/// `kmin`, shifted right by `shift`; then every key of orders is in `[kmin, kmax]` (`pf_ok`).
#[derive(Clone, Copy)]
pub struct PartFn {
    pub direct: bool,
    pub kmin: i64,
    pub kmax: i64,
    pub shift: u64,
    pub pbits: u64,
}

/// The offset of key `k` from `kmin` (for keys in `[kmin, kmax]`).
pub open spec fn koff(pf: PartFn, k: i64) -> u64 {
    (k - pf.kmin) as u64
}

pub open spec fn in_range(pf: PartFn, k: i64) -> bool {
    pf.kmin <= k <= pf.kmax
}

/// The partition of key `k`.
pub open spec fn part_key(pf: PartFn, k: i64) -> int {
    if pf.direct { (koff(pf, k) >> pf.shift) as int } else { part_of(hmix(k), pf.pbits) }
}

/// The partition of orders row `r`.
pub open spec fn prow(okey: Seq<i64>, pf: PartFn, r: int) -> int {
    part_key(pf, okey[r])
}

/// The partition function fits the key column: at most 2^MAX_PBITS partitions; a direct one covers every key with
/// its partitions.
pub open spec fn pf_ok(pf: PartFn, okey: Seq<i64>) -> bool {
    &&& pf.pbits <= MAX_PBITS
    &&& pf.direct ==> {
        &&& pf.kmin <= pf.kmax && pf.shift < 64
        &&& ((koff(pf, pf.kmax) >> pf.shift) as int) < pcount(pf.pbits)
        &&& forall|r: int| 0 <= r < okey.len() ==> #[trigger] in_range(pf, okey[r])
    }
}

/// The partition of a key in range is one of the partitions.
proof fn lemma_key_part(pf: PartFn, k: i64)
    requires
        pf.pbits <= MAX_PBITS,
        pf.direct ==> pf.kmin <= pf.kmax && pf.shift < 64 && ((koff(pf, pf.kmax) >> pf.shift) as int) < pcount(pf.pbits)
            && in_range(pf, k),
    ensures 0 <= part_key(pf, k) < pcount(pf.pbits),
{
    if pf.direct {
        let a = koff(pf, k);
        let b = koff(pf, pf.kmax);
        let s = pf.shift;
        assert(a <= b);
        assert(a <= b ==> (a >> s) <= (b >> s)) by (bit_vector);
    } else {
        lemma_part_bound(hmix(k), pf.pbits);
    }
}

proof fn lemma_row_part(pf: PartFn, okey: Seq<i64>, r: int)
    requires pf_ok(pf, okey), 0 <= r < okey.len(),
    ensures 0 <= prow(okey, pf, r) < pcount(pf.pbits),
{
    if pf.direct {
        assert(in_range(pf, okey[r]));
    }
    lemma_key_part(pf, okey[r]);
}

/// The partition of key `k` (`h` its hash).
fn pkey_exec(pf: PartFn, k: i64, h: u64) -> (p: usize)
    requires
        h == hmix(k), pf.pbits <= MAX_PBITS,
        pf.direct ==> pf.kmin <= pf.kmax && pf.shift < 64 && ((koff(pf, pf.kmax) >> pf.shift) as int) < pcount(pf.pbits)
            && in_range(pf, k),
    ensures p as int == part_key(pf, k), p < pcount(pf.pbits),
    no_unwind
{
    proof { lemma_key_part(pf, k); }
    if pf.direct {
        let d = (k as i128 - pf.kmin as i128) as u64;
        (d >> pf.shift) as usize
    } else {
        part_exec(h, pf.pbits)
    }
}

/// Row `r` passes the filter and is in partition `p`.
pub open spec fn sel(okey: Seq<i64>, f: &Filter, pf: PartFn, r: int, p: int) -> bool {
    passes(f, okey[r]) && prow(okey, pf, r) == p
}

/// The passing rows of `[lo, r)` in partition `p`.
pub open spec fn pc(okey: Seq<i64>, f: &Filter, pf: PartFn, lo: int, r: int, p: int) -> int
    decreases r - lo,
{
    if r <= lo { 0 } else { pc(okey, f, pf, lo, r - 1, p) + if sel(okey, f, pf, r - 1, p) { 1int } else { 0int } }
}

proof fn lemma_pc_mono(okey: Seq<i64>, f: &Filter, pf: PartFn, lo: int, r: int, s: int, p: int)
    requires lo <= r <= s,
    ensures 0 <= pc(okey, f, pf, lo, r, p) <= pc(okey, f, pf, lo, s, p), pc(okey, f, pf, lo, s, p) <= s - lo,
    decreases s - r,
{
    if s > r {
        lemma_pc_mono(okey, f, pf, lo, r, s - 1, p);
    } else {
        lemma_pc_bound(okey, f, pf, lo, r, p);
    }
}

proof fn lemma_pc_bound(okey: Seq<i64>, f: &Filter, pf: PartFn, lo: int, r: int, p: int)
    requires lo <= r,
    ensures 0 <= pc(okey, f, pf, lo, r, p) <= r - lo,
    decreases r - lo,
{
    if r > lo {
        lemma_pc_bound(okey, f, pf, lo, r - 1, p);
    }
}

/// The passing rows of `[lo, r)` in the partitions below `n`.
pub open spec fn pcs(okey: Seq<i64>, f: &Filter, pf: PartFn, lo: int, r: int, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { pcs(okey, f, pf, lo, r, n - 1) + pc(okey, f, pf, lo, r, n - 1) }
}

proof fn lemma_pcs_step(okey: Seq<i64>, f: &Filter, pf: PartFn, lo: int, r: int, n: int)
    requires lo <= r, 0 <= n,
    ensures pcs(okey, f, pf, lo, r + 1, n) == pcs(okey, f, pf, lo, r, n)
        + if passes(f, okey[r]) && prow(okey, pf, r) < n { 1int } else { 0int },
    decreases n,
{
    if n > 0 {
        lemma_pcs_step(okey, f, pf, lo, r, n - 1);
    }
}

/// The passing rows of `[lo, r)` in all partitions: at most the rows of the range.
proof fn lemma_pcs_all(okey: Seq<i64>, f: &Filter, pf: PartFn, lo: int, r: int)
    requires lo <= r, pf.pbits <= MAX_PBITS,
    ensures pcs(okey, f, pf, lo, r, pcount(pf.pbits)) <= r - lo,
    decreases r - lo,
{
    if r > lo {
        lemma_pcs_all(okey, f, pf, lo, r - 1);
        lemma_pcs_step(okey, f, pf, lo, r - 1, pcount(pf.pbits));
    } else {
        lemma_pcs_zero(okey, f, pf, lo, r, pcount(pf.pbits));
    }
}

proof fn lemma_pcs_zero(okey: Seq<i64>, f: &Filter, pf: PartFn, lo: int, r: int, n: int)
    requires r <= lo, 0 <= n,
    ensures pcs(okey, f, pf, lo, r, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_pcs_zero(okey, f, pf, lo, r, n - 1);
    }
}

/// Partition sums below `n` grow with `n`.
proof fn lemma_pcs_mono(okey: Seq<i64>, f: &Filter, pf: PartFn, lo: int, r: int, n: int, m: int)
    requires lo <= r, 0 <= n <= m,
    ensures pcs(okey, f, pf, lo, r, n) <= pcs(okey, f, pf, lo, r, m),
    decreases m - n,
{
    if m > n {
        lemma_pcs_mono(okey, f, pf, lo, r, n, m - 1);
        lemma_pc_bound(okey, f, pf, lo, r, m - 1);
    }
}

// ------------------------------------------------------------------------------------------------ 1, 2: count, scatter

/// An entry: `k` is a key of orders, and `fl` (0 or 1) is whether its order has a high priority.
pub open spec fn ent_ok(sv: StoresView, k: i64, fl: u8) -> bool {
    &&& has_key(ok(sv), k)
    &&& fl <= 1
    &&& (fl == 1) == is_high(prio_at(sv, key_row(ok(sv), k)))
}

/// The entries of one range per partition: partition `p`'s entries are `[start[p], start[p + 1])` of `keys` and
/// `flags`, in row order.
pub struct SplitOut {
    pub keys: Vec<i64>,
    pub flags: Vec<u8>,
    pub start: Vec<usize>,
}

pub open spec fn at(o: &SplitOut, p: int, j: int) -> i64 {
    o.keys@[o.start@[p] + j]
}

pub open spec fn atf(o: &SplitOut, p: int, j: int) -> u8 {
    o.flags@[o.start@[p] + j]
}

pub open spec fn cnt(o: &SplitOut, p: int) -> int {
    o.start@[p + 1] - o.start@[p]
}

/// The key of row `r` is listed under its partition.
pub open spec fn listed(o: &SplitOut, okey: Seq<i64>, pf: PartFn, r: int) -> bool {
    exists|j: int| 0 <= j < cnt(o, prow(okey, pf, r)) && #[trigger] at(o, prow(okey, pf, r), j) == okey[r]
}

/// The key of row `r` is listed under its partition, below the partition's cursor `cur` (during the scatter).
pub open spec fn listed_below(keys: Seq<i64>, start: Seq<usize>, cur: Seq<usize>, okey: Seq<i64>, pf: PartFn, r: int) -> bool {
    exists|j: int| 0 <= j < cur[prow(okey, pf, r)] && #[trigger] keys[start[prow(okey, pf, r)] + j] == okey[r]
}

/// `start` is a prefix sum: non-decreasing, from 0 to the number of entries.
pub open spec fn starts_ok(start: Seq<usize>, np: int, total: int) -> bool {
    &&& start.len() == np + 1
    &&& start[0] == 0
    &&& start[np] == total
    &&& forall|a: int, b: int| 0 <= a <= b <= np ==> #[trigger] start[a] <= #[trigger] start[b]
}

pub open spec fn split_ok(o: &SplitOut, sv: StoresView, f: &Filter, lo: int, hi: int, pf: PartFn) -> bool {
    &&& pf.pbits <= MAX_PBITS
    &&& starts_ok(o.start@, pcount(pf.pbits), o.keys@.len() as int)
    &&& o.flags@.len() == o.keys@.len()
    &&& forall|p: int| 0 <= p < pcount(pf.pbits) ==> #[trigger] cnt(o, p) == pc(ok(sv), f, pf, lo, hi, p)
    &&& forall|p: int, j: int| 0 <= p < pcount(pf.pbits) && 0 <= j < cnt(o, p) ==> ent_ok(sv, #[trigger] at(o, p, j), atf(o, p, j)) && part_key(pf, at(o, p, j)) == p
    &&& forall|r: int| lo <= r < hi && passes(f, ok(sv)[r]) ==> #[trigger] listed(o, ok(sv), pf, r)
}

/// The partition counts of the passing rows of one range.
/// `rs[0..n]` are the passing rows of `[lo, hi)` in ascending order, as offsets from `lo`, and `ks[0..n]` their keys.
#[verifier::opaque]
pub open spec fn list_ok(rs: Seq<u32>, ks: Seq<i64>, n: int, okey: Seq<i64>, f: &Filter, lo: int, hi: int) -> bool {
    &&& 0 <= n <= rs.len() && n <= ks.len()
    &&& forall|j: int| 0 <= j < n ==> lo + (#[trigger] rs[j] as int) < hi && passes(f, okey[lo + rs[j] as int])
            && ks[j] == okey[lo + rs[j] as int]
    &&& forall|a: int, b: int| 0 <= a < b < n ==> #[trigger] rs[a] < #[trigger] rs[b]
    &&& forall|x: int| lo <= x < hi && #[trigger] passes(f, okey[x]) ==> exists|j: int| 0 <= j < n && #[trigger] rs[j] as int == x - lo
}

/// Listing passing row `r` as entry `n`, pushed onto lists of `n` entries.
proof fn lemma_list_push(rs0: Seq<u32>, ks0: Seq<i64>, rs: Seq<u32>, ks: Seq<i64>, n: int, okey: Seq<i64>, f: &Filter,
    lo: int, r: int)
    requires
        list_ok(rs0, ks0, n, okey, f, lo, r), rs0.len() == n, ks0.len() == n, lo <= r, r - lo <= u32::MAX,
        passes(f, okey[r]), rs == rs0.push((r - lo) as u32), ks == ks0.push(okey[r]),
    ensures list_ok(rs, ks, n + 1, okey, f, lo, r + 1),
{
    reveal(list_ok);
    assert(rs[n] as int == r - lo);
    assert forall|j: int| 0 <= j < n + 1 implies lo + (#[trigger] rs[j] as int) < r + 1 && passes(f, okey[lo + rs[j] as int])
        && ks[j] == okey[lo + rs[j] as int] by {
        if j < n { assert(rs[j] == rs0[j] && ks[j] == ks0[j]); }
    }
    assert forall|a: int, b: int| 0 <= a < b < n + 1 implies #[trigger] rs[a] < #[trigger] rs[b] by {
        assert(rs[a] == rs0[a]);
        if b < n { assert(rs[b] == rs0[b]); } else { assert((lo + rs0[a] as int) < r); }
    }
    assert forall|x: int| lo <= x < r + 1 && #[trigger] passes(f, okey[x]) implies
        exists|j: int| 0 <= j < n + 1 && #[trigger] rs[j] as int == x - lo by {
        if x < r {
            let j = choose|j: int| 0 <= j < n && #[trigger] rs0[j] as int == x - lo;
            assert(rs[j] == rs0[j]);
        } else {
            assert(rs[n] as int == x - lo);
        }
    }
}

proof fn lemma_list_empty(rs: Seq<u32>, ks: Seq<i64>, okey: Seq<i64>, f: &Filter, lo: int)
    ensures list_ok(rs, ks, 0, okey, f, lo, lo),
{
    reveal(list_ok);
}

/// Listed row `j`: inside the range, passing, with its key; below the next listed row.
proof fn lemma_list_at(rs: Seq<u32>, ks: Seq<i64>, n: int, okey: Seq<i64>, f: &Filter, lo: int, hi: int, j: int)
    requires list_ok(rs, ks, n, okey, f, lo, hi), 0 <= j < n,
    ensures
        n <= rs.len(), n <= ks.len(), lo + (rs[j] as int) < hi, passes(f, okey[lo + rs[j] as int]),
        ks[j] == okey[lo + rs[j] as int], j + 1 < n ==> rs[j] < rs[j + 1],
{
    reveal(list_ok);
}

proof fn lemma_list_skip(rs: Seq<u32>, ks: Seq<i64>, n: int, okey: Seq<i64>, f: &Filter, lo: int, r: int)
    requires list_ok(rs, ks, n, okey, f, lo, r), lo <= r, !passes(f, okey[r]),
    ensures list_ok(rs, ks, n, okey, f, lo, r + 1),
{
    reveal(list_ok);
    assert forall|j: int| 0 <= j < n implies lo + (#[trigger] rs[j] as int) < r + 1 by {}
    assert forall|x: int| lo <= x < r + 1 && #[trigger] passes(f, okey[x]) implies
        exists|j: int| 0 <= j < n && #[trigger] rs[j] as int == x - lo by {
        assert(x < r);
    }
}

/// Between listed rows no row passes: the rows `[g, x)`, where the listed rows below `j` are below `g` and `x` is
/// listed row `j` (`hi` when `j == n`).
proof fn lemma_gap_free(rs: Seq<u32>, ks: Seq<i64>, n: int, okey: Seq<i64>, f: &Filter, lo: int, hi: int, j: int, g: int,
    x: int)
    requires
        list_ok(rs, ks, n, okey, f, lo, hi), 0 <= j <= n, lo <= g <= x,
        forall|a: int| 0 <= a < j ==> lo + (#[trigger] rs[a] as int) < g,
        j < n ==> x == lo + rs[j] as int,
        j == n ==> x == hi,
    ensures forall|y: int| g <= y < x ==> !#[trigger] passes(f, okey[y]),
{
    reveal(list_ok);
    assert forall|y: int| g <= y < x implies !#[trigger] passes(f, okey[y]) by {
        if passes(f, okey[y]) {
            if j < n { assert((lo + rs[j] as int) < hi); }
            assert(lo <= y < hi);
            let jj = choose|jj: int| 0 <= jj < n && #[trigger] rs[jj] as int == y - lo;
            if jj < j {
                assert((lo + rs[jj] as int) < g);
            } else if jj > j {
                assert(rs[j] < rs[jj]);
            }
        }
    }
}

proof fn lemma_pc_gap(okey: Seq<i64>, f: &Filter, pf: PartFn, lo: int, a: int, b: int, p: int)
    requires lo <= a <= b, forall|y: int| a <= y < b ==> !#[trigger] passes(f, okey[y]),
    ensures pc(okey, f, pf, lo, b, p) == pc(okey, f, pf, lo, a, p),
    decreases b - a,
{
    if b > a {
        lemma_pc_gap(okey, f, pf, lo, a, b - 1, p);
        assert(!passes(f, okey[b - 1]));
    }
}

/// The set bits of `w` (only sizes the row lists).
fn ones(w: u64) -> (c: usize)
    ensures c <= 127,
    no_unwind
{
    let a = w.wrapping_sub((w >> 1u64) & 0x5555_5555_5555_5555u64);
    let b = (a & 0x3333_3333_3333_3333u64).wrapping_add((a >> 2u64) & 0x3333_3333_3333_3333u64);
    let d = b.wrapping_add(b >> 4u64) & 0x0F0F_0F0F_0F0F_0F0Fu64;
    let e = d.wrapping_mul(0x0101_0101_0101_0101u64) >> 56u64;
    let r = e & 127u64;
    proof { assert(r <= 127u64) by (bit_vector) requires r == e & 127u64; }
    r as usize
}

/// Filter bits per set bit (at least 1), and the set bits.
fn bits_per_set(f: &Filter) -> (r: (usize, usize))
    ensures r.0 >= 1, r.1 <= usize::MAX - 128,
{
    let nb = f.bits.len();
    let mut sb: usize = 0;
    let mut i: usize = 0;
    while i < nb
        invariant i <= nb, nb == f.bits@.len(), sb <= usize::MAX - 128,
        decreases nb - i,
    {
        let c = ones(f.bits[i]);
        if sb + c <= usize::MAX - 128 {
            sb = sb + c;
        }
        i = i + 1;
    }
    if nb > usize::MAX / 64 {
        return (1, sb);
    }
    let d = (nb * 64) / (sb + 1);
    (if d == 0 { 1 } else { d }, sb)
}

/// The partition counts of the orders rows `[lo, hi)` (`np` partitions) and, when `list`, their passing rows in lists
/// of at most `cap` entries. The task allocates its counts and lists in `run`.
pub struct CountTask {
    pub okey: &'static [i64],
    pub no: usize,
    pub lo: usize,
    pub hi: usize,
    pub pf: PartFn,
    pub filt: Arc<Filter>,
    pub np: usize,
    pub list: bool,
    pub cap: usize,
}

/// The partition counts of one range, and (when `full`) its passing rows `rs[0..n]` (offsets from the range start)
/// with their keys `ks`.
pub struct CountOut {
    pub hist: Vec<usize>,
    pub rs: Vec<u32>,
    pub ks: Vec<i64>,
    pub n: usize,
    pub full: bool,
}

impl WorkerTask for CountTask {
    type Output = CountOut;

    open spec fn pre(&self) -> bool {
        &&& self.okey@.len() == self.no
        &&& self.lo <= self.hi <= self.no
        &&& pf_ok(self.pf, self.okey@)
        &&& filter_ok(&*self.filt)
        &&& self.np == pcount(self.pf.pbits)
        &&& self.list ==> self.hi - self.lo <= u32::MAX
    }

    open spec fn post(&self, out: CountOut) -> bool {
        &&& out.hist@.len() == pcount(self.pf.pbits)
        &&& forall|p: int| 0 <= p < pcount(self.pf.pbits) ==>
                #[trigger] out.hist@[p] as int == pc(self.okey@, &*self.filt, self.pf, self.lo as int, self.hi as int, p)
        &&& out.full ==> list_ok(out.rs@, out.ks@, out.n as int, self.okey@, &*self.filt, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: CountOut) {
        let CountTask { okey, no, lo, hi, pf, filt, np, list, cap } = self;
        // the counts start at zero; the lists grow to at most `cap` entries (no start values)
        let mut hist = vec![0usize; np];
        let mut rs: Vec<u32> = Vec::with_capacity(cap);
        let mut ks: Vec<i64> = Vec::with_capacity(cap);
        let mut n: usize = 0;
        let mut full = list;
        let ghost okv = okey@;
        let f: &Filter = &*filt;
        proof { lemma_list_empty(rs@, ks@, okv, f, lo as int); }
        let mut r = lo;
        while r < hi
            invariant
                okey@ == okv, okv.len() == no, lo <= r <= hi <= no, pf_ok(pf, okv), filter_ok(f), f == &*filt,
                hist@.len() == pcount(pf.pbits),
                forall|p: int| 0 <= p < pcount(pf.pbits) ==> #[trigger] hist@[p] as int == pc(okv, f, pf, lo as int, r as int, p),
                rs@.len() == n, ks@.len() == n, n <= cap,
                full ==> hi - lo <= u32::MAX && list_ok(rs@, ks@, n as int, okv, f, lo as int, r as int),
            decreases hi - r,
        {
            let k = okey[r];
            let h = hmix_exec(k);
            if passes_exec(f, h, Ghost(k)) {
                proof { if pf.direct { assert(in_range(pf, okv[r as int])); } }
                let p = pkey_exec(pf, k, h);
                proof { lemma_pc_bound(okv, f, pf, lo as int, r as int, p as int); }
                let ghost h0 = hist@;
                hist[p] = hist[p] + 1;
                proof {
                    assert forall|p2: int| 0 <= p2 < pcount(pf.pbits) implies #[trigger] hist@[p2] as int
                        == pc(okv, f, pf, lo as int, r + 1, p2) by {
                        if p2 != p { assert(hist@[p2] == h0[p2]); }
                    }
                }
                if full {
                    if n < cap {
                        let ghost (rs0, ks0) = (rs@, ks@);
                        rs.push((r - lo) as u32);
                        ks.push(k);
                        proof { lemma_list_push(rs0, ks0, rs@, ks@, n as int, okv, f, lo as int, r as int); }
                        n = n + 1;
                    } else {
                        full = false;
                    }
                }
            } else {
                proof { if full { lemma_list_skip(rs@, ks@, n as int, okv, f, lo as int, r as int); } }
            }
            r = r + 1;
        }
        CountOut { hist, rs, ks, n, full }
    }
}

/// The entries of the passing rows of one range, sorted by partition into `keys`/`flags` at the offsets `start`
/// (from the counts).
/// The scatter of the listed rows `rs[0..n]` (offsets from `lo`; the passing rows of `[lo, hi)`) with their keys `ks`:
/// reads only the priorities of these rows.
fn scatter_list(c: Cols, lo: usize, hi: usize, pf: PartFn, f: &Filter, start: &Vec<usize>, keys: Vec<i64>,
    flags: Vec<u8>, cur: Vec<usize>, rs: &Vec<u32>, ks: &Vec<i64>, n: usize, Ghost(sv): Ghost<StoresView>)
    -> (out: (Vec<i64>, Vec<u8>, Vec<usize>))
    requires
        cols_ok(c, sv), lo <= hi <= c.no, pf_ok(pf, ok(sv)), filter_ok(f),
        starts_ok(start@, pcount(pf.pbits), keys@.len() as int), flags@.len() == keys@.len(),
        forall|p: int| 0 <= p < pcount(pf.pbits) ==> #[trigger] start@[p + 1] - start@[p]
            == pc(ok(sv), f, pf, lo as int, hi as int, p),
        cur@ == Seq::new(pcount(pf.pbits) as nat, |_i: int| 0usize),
        list_ok(rs@, ks@, n as int, ok(sv), f, lo as int, hi as int),
    ensures
        out.0@.len() == keys@.len(), out.1@.len() == keys@.len(), out.2@.len() == pcount(pf.pbits),
        forall|p: int| 0 <= p < pcount(pf.pbits) ==> #[trigger] out.2@[p] as int == pc(ok(sv), f, pf, lo as int, hi as int, p),
        forall|p: int, j: int| 0 <= p < pcount(pf.pbits) && 0 <= j < out.2@[p] ==>
            ent_ok(sv, #[trigger] out.0@[start@[p] + j], out.1@[start@[p] + j]) && part_key(pf, out.0@[start@[p] + j]) == p,
        forall|x: int| lo <= x < hi && passes(f, ok(sv)[x]) ==> #[trigger] listed_below(out.0@, start@, out.2@, ok(sv), pf, x),
    no_unwind
{
    let mut keys = keys;
    let mut flags = flags;
    let mut cur = cur;
    let ghost okv = ok(sv);
    let ghost np = pcount(pf.pbits);
    let ghost total = keys@.len() as int;
    let ghost mut gr: int = lo as int;
    let mut j: usize = 0;
    while j < n
        invariant
            cols_ok(c, sv), okv == ok(sv), okv.len() == c.no, lo <= gr <= hi <= c.no, pf_ok(pf, okv),
            np == pcount(pf.pbits), filter_ok(f),
            keys@.len() == total, flags@.len() == total, cur@.len() == np,
            starts_ok(start@, np, total),
            forall|p: int| 0 <= p < np ==> #[trigger] start@[p + 1] - start@[p] == pc(okv, f, pf, lo as int, hi as int, p),
            forall|p: int| 0 <= p < np ==> #[trigger] cur@[p] as int == pc(okv, f, pf, lo as int, gr, p),
            forall|p: int, i: int| 0 <= p < np && 0 <= i < cur@[p] ==>
                ent_ok(sv, #[trigger] keys@[start@[p] + i], flags@[start@[p] + i]) && part_key(pf, keys@[start@[p] + i]) == p,
            forall|x: int| lo <= x < gr && passes(f, okv[x]) ==> #[trigger] listed_below(keys@, start@, cur@, okv, pf, x),
            list_ok(rs@, ks@, n as int, okv, f, lo as int, hi as int),
            j <= n,
            forall|a: int| 0 <= a < j ==> lo + (#[trigger] rs@[a] as int) < gr,
            j < n ==> gr <= lo + rs@[j as int] as int,
        decreases n - j,
    {
        proof { lemma_list_at(rs@, ks@, n as int, okv, f, lo as int, hi as int, j as int); }
        let x = lo + rs[j] as usize;
        let k = ks[j];
        proof {
            let g0 = gr;
            lemma_gap_free(rs@, ks@, n as int, okv, f, lo as int, hi as int, j as int, g0, x as int);
            assert forall|p: int| 0 <= p < np implies #[trigger] cur@[p] as int == pc(okv, f, pf, lo as int, x as int, p) by {
                lemma_pc_gap(okv, f, pf, lo as int, g0, x as int, p);
            }
            assert forall|y: int| lo <= y < x && passes(f, okv[y]) implies #[trigger] listed_below(keys@, start@, cur@, okv, pf, y) by {
                if y >= g0 { assert(!passes(f, okv[y])); }
            }
            gr = x as int;
            assert(passes(f, okv[x as int]) && k == okv[x as int]);
        }
        proof {
            assert(0 <= oprio(sv).offsets[x as int] <= oprio(sv).offsets[x + 1] <= oprio(sv).bytes.len());
        }
        let a = c.poff[x];
        let b = c.poff[x + 1];
        let fl = prio_flag(&c, a as usize, b - a, Ghost(sv));
        proof { if pf.direct { assert(in_range(pf, okv[x as int])); } }
        let h = hmix_exec(k);
        let p = pkey_exec(pf, k, h);
        let cc = cur[p];
        let s0 = start[p];
        proof {
            lemma_pc_mono(okv, f, pf, lo as int, x + 1, hi as int, p as int);
            assert(pc(okv, f, pf, lo as int, x + 1, p as int) == cc + 1);
            assert(start@[p as int] <= start@[p + 1] && start@[p + 1] <= start@[np]);
            lemma_key_row(sv, k, x as int);
            assert(oprio(sv).bytes.subrange(a as int, b as int) == prio_at(sv, x as int));
            assert(ent_ok(sv, k, fl));
        }
        let ghost (keys0, flags0, cur0) = (keys@, flags@, cur@);
        keys[s0 + cc] = k;
        flags[s0 + cc] = fl;
        cur[p] = cc + 1;
        proof {
            assert forall|p2: int, j2: int| 0 <= p2 < np && 0 <= j2 < cur0[p2] implies
                #[trigger] keys@[start@[p2] + j2] == keys0[start@[p2] + j2]
                && flags@[start@[p2] + j2] == flags0[start@[p2] + j2] by {
                lemma_pc_mono(okv, f, pf, lo as int, x as int, hi as int, p2);
                if p2 < p {
                    assert(start@[p2 + 1] <= start@[p as int]);
                } else if p2 > p {
                    assert(start@[p + 1] <= start@[p2]);
                }
            }
            assert forall|p2: int| 0 <= p2 < np implies #[trigger] cur@[p2] as int == pc(okv, f, pf, lo as int, x + 1, p2) by {
                if p2 != p { assert(cur@[p2] == cur0[p2]); }
            }
            assert forall|p2: int, j2: int| 0 <= p2 < np && 0 <= j2 < cur@[p2] implies
                ent_ok(sv, #[trigger] keys@[start@[p2] + j2], flags@[start@[p2] + j2])
                && part_key(pf, keys@[start@[p2] + j2]) == p2 by {
                if !(p2 == p && j2 == cc) {
                    assert(cur0[p2] == if p2 == p { cc } else { cur@[p2] });
                    assert(keys@[start@[p2] + j2] == keys0[start@[p2] + j2]);
                }
            }
            assert forall|y: int| lo <= y < x + 1 && passes(f, okv[y]) implies
                #[trigger] listed_below(keys@, start@, cur@, okv, pf, y) by {
                let py = prow(okv, pf, y);
                lemma_row_part(pf, okv, y);
                if y < x {
                    assert(listed_below(keys0, start@, cur0, okv, pf, y));
                    let jy = choose|jy: int| 0 <= jy < cur0[py] && #[trigger] keys0[start@[py] + jy] == okv[y];
                    assert(keys@[start@[py] + jy] == keys0[start@[py] + jy]);
                    assert(cur0[py] <= cur@[py]);
                } else {
                    assert(keys@[start@[py] + cc] == okv[y]);
                }
            }
        }
        j = j + 1;
        proof {
            gr = x + 1;
            if j < n { lemma_list_at(rs@, ks@, n as int, okv, f, lo as int, hi as int, (j - 1) as int); }
        }
    }
    proof {
        let g0 = gr;
        lemma_gap_free(rs@, ks@, n as int, okv, f, lo as int, hi as int, n as int, g0, hi as int);
        assert forall|p: int| 0 <= p < np implies #[trigger] cur@[p] as int == pc(okv, f, pf, lo as int, hi as int, p) by {
            lemma_pc_gap(okv, f, pf, lo as int, g0, hi as int, p);
        }
        assert forall|y: int| lo <= y < hi && passes(f, okv[y]) implies #[trigger] listed_below(keys@, start@, cur@, okv, pf, y) by {
            if y >= g0 { assert(!passes(f, okv[y])); }
        }
    }
    (keys, flags, cur)
}

/// The entries of the passing orders rows `[lo, hi)` (range `t`, its counts and lists `cl[t]`), sorted by partition
/// (`np` partitions) at the offsets `start` into `total` entries. The task allocates its entries in `run`.
pub struct ScatterTask {
    pub c: Cols,
    pub lo: usize,
    pub hi: usize,
    pub pf: PartFn,
    pub filt: Arc<Filter>,
    pub start: Vec<usize>,
    pub total: usize,
    pub np: usize,
    pub cl: Arc<Vec<CountOut>>,
    pub t: usize,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for ScatterTask {
    type Output = SplitOut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& self.lo <= self.hi <= self.c.no
        &&& pf_ok(self.pf, ok(self.sv@))
        &&& filter_ok(&*self.filt)
        &&& self.np == pcount(self.pf.pbits)
        &&& starts_ok(self.start@, pcount(self.pf.pbits), self.total as int)
        &&& forall|p: int| 0 <= p < pcount(self.pf.pbits) ==> #[trigger] self.start@[p + 1] - self.start@[p]
                == pc(ok(self.sv@), &*self.filt, self.pf, self.lo as int, self.hi as int, p)
        &&& self.t < self.cl@.len()
        &&& (self.cl@[self.t as int].full ==> list_ok(self.cl@[self.t as int].rs@, self.cl@[self.t as int].ks@,
                self.cl@[self.t as int].n as int, ok(self.sv@), &*self.filt, self.lo as int, self.hi as int))
    }

    open spec fn post(&self, out: SplitOut) -> bool {
        split_ok(&out, self.sv@, &*self.filt, self.lo as int, self.hi as int, self.pf)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: SplitOut) {
        let ScatterTask { c, lo, hi, pf, filt, start, total: entries, np: nparts, cl, t, sv } = self;
        // every entry is written at its partition's offset; the cursors start at zero
        let mut keys = vec![0i64; entries];
        let mut flags = vec![0u8; entries];
        let mut cur = vec![0usize; nparts];
        proof { assert(cur@ =~= Seq::new(pcount(pf.pbits) as nat, |_i: int| 0usize)); }
        let f: &Filter = &*filt;
        let ghost okv = ok(sv@);
        let ghost np = pcount(pf.pbits);
        let ghost total = keys@.len() as int;
        let co: &CountOut = &cl[t];
        if co.full {
            // only the listed rows
            let (k2, f2, c2) = scatter_list(c, lo, hi, pf, f, &start, keys, flags, cur, &co.rs, &co.ks, co.n, Ghost(sv@));
            keys = k2;
            flags = f2;
            cur = c2;
        } else {
        let mut r = lo;
        while r < hi
            invariant
                cols_ok(c, sv@), okv == ok(sv@), okv.len() == c.no, lo <= r <= hi <= c.no, pf_ok(pf, okv),
                np == pcount(pf.pbits), filter_ok(f), f == &*filt,
                keys@.len() == total, flags@.len() == total, cur@.len() == np,
                starts_ok(start@, np, total),
                forall|p: int| 0 <= p < np ==> #[trigger] start@[p + 1] - start@[p] == pc(okv, f, pf, lo as int, hi as int, p),
                forall|p: int| 0 <= p < np ==> #[trigger] cur@[p] as int == pc(okv, f, pf, lo as int, r as int, p),
                forall|p: int, j: int| 0 <= p < np && 0 <= j < cur@[p] ==>
                    ent_ok(sv@, #[trigger] keys@[start@[p] + j], flags@[start@[p] + j]) && part_key(pf, keys@[start@[p] + j]) == p,
                forall|x: int| lo <= x < r && passes(f, okv[x]) ==> #[trigger] listed_below(keys@, start@, cur@, okv, pf, x),
            decreases hi - r,
        {
            let k = c.okey[r];
            let h = hmix_exec(k);
            if passes_exec(f, h, Ghost(k)) {
                // the flag of a passing row only
                proof {
                    assert(0 <= oprio(sv@).offsets[r as int] <= oprio(sv@).offsets[r + 1] <= oprio(sv@).bytes.len());
                }
                let a = c.poff[r];
                let b = c.poff[r + 1];
                let fl = prio_flag(&c, a as usize, b - a, sv);
                proof { if pf.direct { assert(in_range(pf, okv[r as int])); } }
                let p = pkey_exec(pf, k, h);
                let cc = cur[p];
                let s0 = start[p];
                proof {
                    lemma_pc_mono(okv, f, pf, lo as int, r + 1, hi as int, p as int);
                    assert(pc(okv, f, pf, lo as int, r + 1, p as int) == cc + 1);
                    assert(start@[p as int] <= start@[p + 1] && start@[p + 1] <= start@[np]);
                    lemma_key_row(sv@, k, r as int);
                    assert(oprio(sv@).bytes.subrange(a as int, b as int) == prio_at(sv@, r as int));
                    assert(ent_ok(sv@, k, fl));
                }
                let ghost (keys0, flags0, cur0) = (keys@, flags@, cur@);
                keys[s0 + cc] = k;
                flags[s0 + cc] = fl;
                cur[p] = cc + 1;
                proof {
                    // the slots of other listed rows keep their values
                    assert forall|p2: int, j2: int| 0 <= p2 < np && 0 <= j2 < cur0[p2] implies
                        #[trigger] keys@[start@[p2] + j2] == keys0[start@[p2] + j2]
                        && flags@[start@[p2] + j2] == flags0[start@[p2] + j2] by {
                        lemma_pc_mono(okv, f, pf, lo as int, r as int, hi as int, p2);
                        if p2 < p {
                            assert(start@[p2 + 1] <= start@[p as int]);
                        } else if p2 > p {
                            assert(start@[p + 1] <= start@[p2]);
                        }
                    }
                    assert forall|p2: int| 0 <= p2 < np implies #[trigger] cur@[p2] as int == pc(okv, f, pf, lo as int, r + 1, p2) by {
                        if p2 != p { assert(cur@[p2] == cur0[p2]); }
                    }
                    assert forall|p2: int, j2: int| 0 <= p2 < np && 0 <= j2 < cur@[p2] implies
                        ent_ok(sv@, #[trigger] keys@[start@[p2] + j2], flags@[start@[p2] + j2])
                        && part_key(pf, keys@[start@[p2] + j2]) == p2 by {
                        if !(p2 == p && j2 == cc) {
                            assert(cur0[p2] == if p2 == p { cc } else { cur@[p2] });
                            assert(keys@[start@[p2] + j2] == keys0[start@[p2] + j2]);
                        }
                    }
                    assert forall|x: int| lo <= x < r + 1 && passes(f, okv[x]) implies
                        #[trigger] listed_below(keys@, start@, cur@, okv, pf, x) by {
                        let px = prow(okv, pf, x);
                        lemma_row_part(pf, okv, x);
                        if x < r {
                            assert(listed_below(keys0, start@, cur0, okv, pf, x));
                            let jx = choose|jx: int| 0 <= jx < cur0[px] && #[trigger] keys0[start@[px] + jx] == okv[x];
                            assert(keys@[start@[px] + jx] == keys0[start@[px] + jx]);
                            assert(cur0[px] <= cur@[px]);
                        } else {
                            assert(keys@[start@[px] + cc] == okv[x]);
                        }
                    }
                }
            } else {
                proof {
                    assert forall|p2: int| 0 <= p2 < np implies #[trigger] cur@[p2] as int == pc(okv, f, pf, lo as int, r + 1, p2) by {}
                }
            }
            r = r + 1;
        }
        }
        proof {
            let o = SplitOut { keys, flags, start };
            assert forall|p: int, j: int| 0 <= p < np && 0 <= j < cnt(&o, p) implies
                ent_ok(sv@, #[trigger] at(&o, p, j), atf(&o, p, j)) && part_key(pf, at(&o, p, j)) == p by {
                assert(cur@[p] as int == pc(okv, f, pf, lo as int, hi as int, p));
                assert(ent_ok(sv@, keys@[start@[p] + j], flags@[start@[p] + j]) && part_key(pf, keys@[start@[p] + j]) == p);
            }
            assert forall|p: int| 0 <= p < np implies #[trigger] cnt(&o, p) == pc(okv, f, pf, lo as int, hi as int, p) by {}
            assert forall|x: int| lo <= x < hi && passes(f, okv[x]) implies #[trigger] listed(&o, okv, pf, x) by {
                let px = prow(okv, pf, x);
                lemma_row_part(pf, okv, x);
                assert(listed_below(keys@, start@, cur@, okv, pf, x));
                let jx = choose|jx: int| 0 <= jx < cur@[px] && #[trigger] keys@[start@[px] + jx] == okv[x];
                assert(cur@[px] as int == pc(okv, f, pf, lo as int, hi as int, px));
                assert(at(&o, px, jx) == okv[x]);
            }
        }
        SplitOut { keys, flags, start }
    }
}

// ------------------------------------------------------------------------------------------------ priority flag

/// Packs bytes `b0 .. b7` little-endian; the packing equals the packing of `1-URGENT` exactly when every byte does,
/// and its low six bytes equal those of `2-HIGH` exactly when the first six bytes do.
proof fn lemma_pack(b0: u64, b1: u64, b2: u64, b3: u64, b4: u64, b5: u64, b6: u64, b7: u64, x: u64)
    requires
        b0 < 256, b1 < 256, b2 < 256, b3 < 256, b4 < 256, b5 < 256, b6 < 256, b7 < 256,
        x == b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64),
    ensures
        (x == 0x544E_4547_5255_2D31u64) == (b0 == 49 && b1 == 45 && b2 == 85 && b3 == 82 && b4 == 71 && b5 == 69
            && b6 == 78 && b7 == 84),
        ((x & 0xFFFF_FFFF_FFFFu64) == 0x4847_4948_2D32u64) == (b0 == 50 && b1 == 45 && b2 == 72 && b3 == 73 && b4 == 71
            && b5 == 72),
{
    assert((x == 0x544E_4547_5255_2D31u64) == (b0 == 49 && b1 == 45 && b2 == 85 && b3 == 82 && b4 == 71 && b5 == 69
            && b6 == 78 && b7 == 84)) by (bit_vector)
        requires
            b0 < 256, b1 < 256, b2 < 256, b3 < 256, b4 < 256, b5 < 256, b6 < 256, b7 < 256,
            x == b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64);
    assert(((x & 0xFFFF_FFFF_FFFFu64) == 0x4847_4948_2D32u64) == (b0 == 50 && b1 == 45 && b2 == 72 && b3 == 73 && b4 == 71
            && b5 == 72)) by (bit_vector)
        requires
            b0 < 256, b1 < 256, b2 < 256, b3 < 256, b4 < 256, b5 < 256, b6 < 256, b7 < 256,
            x == b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64);
}

/// The priority flag (1: `1-URGENT` or `2-HIGH`) of the bytes `a .. a + l` of `o_orderpriority`, without branches on
/// the bytes: the eight bytes from `a` packed in one word and compared with both priorities.
pub fn prio_flag(c: &Cols, a: usize, l: i64, Ghost(sv): Ghost<StoresView>) -> (f: u8)
    requires cols_ok(*c, sv), l >= 0, a + l <= c.npb,
    ensures f <= 1, (f == 1) == is_high(oprio(sv).bytes.subrange(a as int, a + l)),
    no_unwind
{
    if a > c.npb || c.npb - a < 8 {
        let h = prio_high(c, a, l, Ghost(sv));
        return if h { 1 } else { 0 };
    }
    let ghost bs = oprio(sv).bytes.subrange(a as int, a + l);
    let b0 = c.pbytes[a] as u64;
    let b1 = c.pbytes[a + 1] as u64;
    let b2 = c.pbytes[a + 2] as u64;
    let b3 = c.pbytes[a + 3] as u64;
    let b4 = c.pbytes[a + 4] as u64;
    let b5 = c.pbytes[a + 5] as u64;
    let b6 = c.pbytes[a + 6] as u64;
    let b7 = c.pbytes[a + 7] as u64;
    let x = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24) | (b4 << 32) | (b5 << 40) | (b6 << 48) | (b7 << 56);
    let e8 = ((l == 8) as u8) & ((x == 0x544E_4547_5255_2D31u64) as u8);
    let e6 = ((l == 6) as u8) & (((x & 0xFFFF_FFFF_FFFFu64) == 0x4847_4948_2D32u64) as u8);
    let f = e8 | e6;
    proof {
        lemma_pack(b0, b1, b2, b3, b4, b5, b6, b7, x);
        let (u8a, u8b) = ((l == 8) as u8, (x == 0x544E_4547_5255_2D31u64) as u8);
        let (u6a, u6b) = ((l == 6) as u8, ((x & 0xFFFF_FFFF_FFFFu64) == 0x4847_4948_2D32u64) as u8);
        assert(f <= 1 && (f == 1) == ((u8a == 1 && u8b == 1) || (u6a == 1 && u6b == 1))) by (bit_vector)
            requires u8a <= 1, u8b <= 1, u6a <= 1, u6b <= 1, f == (u8a & u8b) | (u6a & u6b);
        if l == 8 {
            assert(bs.len() == 8);
            if x == 0x544E_4547_5255_2D31u64 {
                assert(bs =~= urgent());
            } else if bs == urgent() {
                assert(bs[0] == 49u8 && bs[1] == 45u8 && bs[2] == 85u8 && bs[3] == 82u8);
                assert(bs[4] == 71u8 && bs[5] == 69u8 && bs[6] == 78u8 && bs[7] == 84u8);
            }
            assert(bs.len() != high2().len());
        } else if l == 6 {
            assert(bs.len() == 6);
            if (x & 0xFFFF_FFFF_FFFFu64) == 0x4847_4948_2D32u64 {
                assert(bs =~= high2());
            } else if bs == high2() {
                assert(bs[0] == 50u8 && bs[1] == 45u8 && bs[2] == 72u8 && bs[3] == 73u8);
                assert(bs[4] == 71u8 && bs[5] == 72u8);
            }
            assert(bs.len() != urgent().len());
        } else {
            assert(bs.len() != urgent().len());
            assert(bs.len() != high2().len());
        }
    }
    f
}

// ------------------------------------------------------------------------------------------------ 3: tables

/// The table of one partition. Hashed (`!direct`): open addressing over `ns` slots, slot `s` holding a key `tk[s]`
/// and its state `ts[s]` (0: empty, else 1 + the flag); a key's search starts at its home slot (`home`: the low bits
/// of its hash, at most `bmask`) and moves up. Direct: the state of key `k` of the partition at `st[dslot(k)]`, the
/// low `shift` bits of its offset (0: no order, else 1 + the flag).
pub struct FPart {
    pub tk: Vec<i64>,
    pub ts: Vec<u8>,
    pub ns: usize,
    pub bmask: u64,
    pub st: Vec<u8>,
}

pub open spec fn home(k: i64, bmask: u64) -> int {
    (hmix(k) & bmask) as int
}

pub open spec fn occ(ts: Seq<u8>, s: int) -> bool {
    ts[s] != 0
}

/// Slot `s`, when occupied, holds an entry whose search passes only occupied slots from its home to `s`.
pub open spec fn slot_ok(tk: Seq<i64>, ts: Seq<u8>, bmask: u64, sv: StoresView, s: int) -> bool {
    occ(ts, s) ==> {
        &&& ts[s] <= 2
        &&& ent_ok(sv, tk[s], (ts[s] - 1) as u8)
        &&& home(tk[s], bmask) <= s
        &&& forall|x: int| home(tk[s], bmask) <= x < s ==> occ(ts, x)
    }
}

pub open spec fn oa_ok(tk: Seq<i64>, ts: Seq<u8>, ns: int, bmask: u64, sv: StoresView) -> bool {
    &&& tk.len() == ns && ts.len() == ns
    &&& bmask < ns
    &&& forall|s: int| 0 <= s < ns ==> #[trigger] slot_ok(tk, ts, bmask, sv, s)
}

/// The occupied slots of `[lo, hi)`.
pub open spec fn occ_n(ts: Seq<u8>, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if hi <= lo { 0 } else { occ_n(ts, lo, hi - 1) + if occ(ts, hi - 1) { 1int } else { 0int } }
}

proof fn lemma_occ_split(ts: Seq<u8>, lo: int, mid: int, hi: int)
    requires lo <= mid <= hi,
    ensures occ_n(ts, lo, hi) == occ_n(ts, lo, mid) + occ_n(ts, mid, hi),
    decreases hi - mid,
{
    if hi > mid {
        lemma_occ_split(ts, lo, mid, hi - 1);
    }
}

proof fn lemma_occ_nonneg(ts: Seq<u8>, lo: int, hi: int)
    ensures occ_n(ts, lo, hi) >= 0,
    decreases hi - lo,
{
    if hi > lo {
        lemma_occ_nonneg(ts, lo, hi - 1);
    }
}

proof fn lemma_occ_full(ts: Seq<u8>, lo: int, hi: int)
    requires lo <= hi, forall|x: int| lo <= x < hi ==> occ(ts, x),
    ensures occ_n(ts, lo, hi) == hi - lo,
    decreases hi - lo,
{
    if hi > lo {
        lemma_occ_full(ts, lo, hi - 1);
    }
}

proof fn lemma_occ_zero(ts: Seq<u8>, lo: int, hi: int)
    requires forall|x: int| lo <= x < hi ==> !occ(ts, x),
    ensures occ_n(ts, lo, hi) == 0,
    decreases hi - lo,
{
    if hi > lo {
        lemma_occ_zero(ts, lo, hi - 1);
    }
}

/// Filling empty slot `s` adds one occupied slot to the ranges that hold `s`.
proof fn lemma_occ_set(ts: Seq<u8>, ts2: Seq<u8>, s: int, lo: int, hi: int)
    requires !occ(ts, s), occ(ts2, s), forall|x: int| x != s ==> (occ(ts2, x) == occ(ts, x)),
    ensures occ_n(ts2, lo, hi) == occ_n(ts, lo, hi) + if lo <= s < hi { 1int } else { 0int },
    decreases hi - lo,
{
    if hi > lo {
        lemma_occ_set(ts, ts2, s, lo, hi - 1);
    }
}

/// The direct slot of key `k`: the low `shift` bits of its offset.
pub open spec fn wmask_of(shift: u64) -> u64 {
    ((1u64 << shift) - 1) as u64
}

pub open spec fn dslot(pf: PartFn, k: i64) -> int {
    (koff(pf, k) & wmask_of(pf.shift)) as int
}

/// The direct states of partition `p`: a set state is the flag of every key of the partition at that slot (there
/// is at most one).
pub open spec fn st_ok(st: Seq<u8>, pf: PartFn, p: int, sv: StoresView) -> bool {
    forall|k: i64| in_range(pf, k) && part_key(pf, k) == p && st[#[trigger] dslot(pf, k)] != 0
        ==> st[dslot(pf, k)] <= 2 && ent_ok(sv, k, (st[dslot(pf, k)] - 1) as u8)
}

/// Two keys in range with the same partition and direct slot are equal.
proof fn lemma_dslot_inj(pf: PartFn, k1: i64, k2: i64)
    requires
        pf.shift < 64, in_range(pf, k1), in_range(pf, k2), part_key(pf, k1) == part_key(pf, k2), pf.direct,
        dslot(pf, k1) == dslot(pf, k2),
    ensures k1 == k2,
{
    let a = koff(pf, k1);
    let b = koff(pf, k2);
    let s = pf.shift;
    assert((a >> s) == (b >> s));
    assert((a & wmask_of(s)) == (b & wmask_of(s)));
    assert(((a >> s) == (b >> s) && (a & (((1u64 << s) - 1) as u64)) == (b & (((1u64 << s) - 1) as u64))) ==> a == b)
        by (bit_vector) requires s < 64;
}

/// The direct slot of a key is below the partition width.
proof fn lemma_dslot_bound(pf: PartFn, k: i64)
    requires pf.shift < 64,
    ensures 0 <= dslot(pf, k) <= wmask_of(pf.shift),
{
    let a = koff(pf, k);
    let s = pf.shift;
    assert((a & (((1u64 << s) - 1) as u64)) <= (((1u64 << s) - 1) as u64)) by (bit_vector) requires s < 64;
}

/// `2^shift` slots: the direct width.
pub proof fn lemma_wmask(s: u64)
    requires s < 64,
    ensures (1u64 << s) as int == wmask_of(s) as int + 1, (1u64 << s) >= 1,
{
    assert(((((1u64 << s) - 1) as u64) as int) + 1 == (1u64 << s) as int && (1u64 << s) >= 1) by (bit_vector) requires s < 64;
}

/// The direct slot of key `k` (in range), computed.
fn dslot_exec(pf: PartFn, k: i64) -> (i: usize)
    requires pf.shift < 64, in_range(pf, k), (wmask_of(pf.shift) as int) < usize::MAX,
    ensures i as int == dslot(pf, k),
    no_unwind
{
    proof {
        lemma_wmask(pf.shift);
        lemma_dslot_bound(pf, k);
    }
    let d = (k as i128 - pf.kmin as i128) as u64;
    let wm = (1u64 << pf.shift) - 1;
    proof {
        assert(d == koff(pf, k));
        assert(wm == wmask_of(pf.shift));
        assert((d & wm) <= wm) by (bit_vector);
    }
    (d & wm) as usize
}

/// A partition's table holds entries (keys of orders with their priority flags) of its partition.
pub open spec fn fpart_ok(pt: &FPart, pf: PartFn, p: int, sv: StoresView) -> bool {
    if pf.direct {
        &&& pt.st@.len() == wmask_of(pf.shift) as int + 1
        &&& st_ok(pt.st@, pf, p, sv)
    } else {
        oa_ok(pt.tk@, pt.ts@, pt.ns as int, pt.bmask, sv)
    }
}

/// Key `k` has an entry in a table (`tk`/`ts` of `ns` slots, or the direct states `st`).
pub open spec fn has_ent(tk: Seq<i64>, ts: Seq<u8>, ns: int, st: Seq<u8>, pf: PartFn, k: i64) -> bool {
    if pf.direct {
        st[dslot(pf, k)] != 0
    } else {
        exists|s: int| 0 <= s < ns && occ(ts, s) && #[trigger] tk[s] == k
    }
}

pub open spec fn has_entry_part(pt: &FPart, pf: PartFn, k: i64) -> bool {
    has_ent(pt.tk@, pt.ts@, pt.ns as int, pt.st@, pf, k)
}

/// The tables only grow: hashed slots only fill, direct states only become set.
pub open spec fn grows(tk0: Seq<i64>, ts0: Seq<u8>, st0: Seq<u8>, tk1: Seq<i64>, ts1: Seq<u8>, st1: Seq<u8>, ns: int, pf: PartFn) -> bool {
    &&& pf.direct ==> st1.len() == st0.len() && forall|i: int| 0 <= i < st0.len() && st0[i] != 0 ==> #[trigger] st1[i] != 0
    &&& !pf.direct ==> forall|s: int| 0 <= s < ns && ts0[s] != 0 ==> #[trigger] ts1[s] != 0 && tk1[s] == tk0[s]
}

/// Entries stay when the tables grow.
proof fn lemma_has_ent_mono(tk0: Seq<i64>, ts0: Seq<u8>, st0: Seq<u8>, tk1: Seq<i64>, ts1: Seq<u8>, st1: Seq<u8>, ns: int,
    pf: PartFn, k: i64)
    requires
        grows(tk0, ts0, st0, tk1, ts1, st1, ns, pf),
        pf.direct ==> pf.shift < 64 && st0.len() == wmask_of(pf.shift) as int + 1,
        has_ent(tk0, ts0, ns, st0, pf, k),
    ensures has_ent(tk1, ts1, ns, st1, pf, k),
{
    if pf.direct {
        lemma_dslot_bound(pf, k);
        assert(st1[dslot(pf, k)] != 0);
    } else {
        let s = choose|s: int| 0 <= s < ns && occ(ts0, s) && #[trigger] tk0[s] == k;
        assert(ts0[s] != 0);
        assert(ts1[s] != 0 && tk1[s] == tk0[s]);
        assert(occ(ts1, s) && tk1[s] == k);
    }
}

/// Inserts entry `(k, fl)` (of partition `p`) into a hashed table holding `e < n` entries, `ns = bmask + 1 + n`.
fn oa_insert(tk: &mut Vec<i64>, ts: &mut Vec<u8>, ns: usize, bmask: u64, k: i64, fl: u8, Ghost(e): Ghost<int>,
    Ghost(n): Ghost<int>, Ghost(sv): Ghost<StoresView>)
    requires
        oa_ok(old(tk)@, old(ts)@, ns as int, bmask, sv), ns == bmask as int + 1 + n,
        occ_n(old(ts)@, 0, ns as int) == e, 0 <= e < n,
        ent_ok(sv, k, fl),
    ensures
        oa_ok(final(tk)@, final(ts)@, ns as int, bmask, sv),
        occ_n(final(ts)@, 0, ns as int) == e + 1,
        has_ent(final(tk)@, final(ts)@, ns as int, Seq::empty(), PartFn { direct: false, kmin: 0, kmax: 0, shift: 0, pbits: 0 }, k),
        forall|s: int| 0 <= s < ns && old(ts)@[s] != 0 ==> #[trigger] final(ts)@[s] != 0 && final(tk)@[s] == old(tk)@[s],
    no_unwind
{
    let h = hmix_exec(k);
    proof { lemma_mask_bound(h, bmask); }
    let hm = (h & bmask) as usize;
    proof { assert(hm as int == home(k, bmask)); }
    let mut s = hm;
    while ts[s] != 0
        invariant
            oa_ok(tk@, ts@, ns as int, bmask, sv), ns == bmask as int + 1 + n, occ_n(ts@, 0, ns as int) == e, e < n,
            hm as int == home(k, bmask), hm <= bmask, hm <= s, s <= bmask as int + e,
            forall|x: int| hm <= x < s ==> occ(ts@, x),
        decreases bmask as int + e - s,
    {
        proof {
            assert(occ(ts@, s as int));
            lemma_occ_full(ts@, hm as int, s + 1);
            lemma_occ_split(ts@, 0, hm as int, s + 1);
            lemma_occ_split(ts@, 0, s + 1, ns as int);
            lemma_occ_nonneg(ts@, 0, hm as int);
            lemma_occ_nonneg(ts@, s + 1, ns as int);
        }
        s = s + 1;
    }
    let ghost (tk0, ts0) = (tk@, ts@);
    tk[s] = k;
    ts[s] = fl + 1;
    proof {
        let (tk1, ts1) = (tk@, ts@);
        assert forall|x: int| x != s implies (occ(ts1, x) == occ(ts0, x)) by {
            if 0 <= x < ns { assert(ts1[x] == ts0[x]); }
        }
        lemma_occ_set(ts0, ts1, s as int, 0, ns as int);
        assert forall|s2: int| 0 <= s2 < ns implies #[trigger] slot_ok(tk1, ts1, bmask, sv, s2) by {
            if s2 == s {
                assert(tk1[s2] == k && ts1[s2] == fl + 1);
                assert(((fl + 1) - 1) as u8 == fl);
            } else {
                assert(slot_ok(tk0, ts0, bmask, sv, s2));
                assert(tk1[s2] == tk0[s2] && ts1[s2] == ts0[s2]);
                if occ(ts1, s2) {
                    assert forall|x: int| home(tk1[s2], bmask) <= x < s2 implies occ(ts1, x) by {
                        assert(occ(ts0, x));
                        if x != s { assert(ts1[x] == ts0[x]); }
                    }
                }
            }
        }
        assert(occ(ts1, s as int) && tk1[s as int] == k);
        assert forall|s2: int| 0 <= s2 < ns && ts0[s2] != 0 implies #[trigger] ts1[s2] != 0 && tk1[s2] == tk0[s2] by {
            assert(s2 != s);
        }
    }
}

/// Sets the direct state of entry `(k, fl)` of partition `p`.
fn direct_set(st: &mut Vec<u8>, pf: PartFn, p: usize, k: i64, fl: u8, Ghost(sv): Ghost<StoresView>)
    requires
        pf.direct, pf.shift < 64, old(st)@.len() == wmask_of(pf.shift) as int + 1, st_ok(old(st)@, pf, p as int, sv),
        in_range(pf, k), part_key(pf, k) == p, ent_ok(sv, k, fl),
    ensures
        final(st)@.len() == old(st)@.len(), st_ok(final(st)@, pf, p as int, sv),
        final(st)@[dslot(pf, k)] != 0,
        forall|i: int| 0 <= i < old(st)@.len() && old(st)@[i] != 0 ==> #[trigger] final(st)@[i] != 0,
    no_unwind
{
    let _len = st.len();
    let i = dslot_exec(pf, k);
    proof { lemma_dslot_bound(pf, k); }
    let ghost st0 = st@;
    st[i] = fl + 1;
    proof {
        assert forall|k2: i64| in_range(pf, k2) && part_key(pf, k2) == p && st@[#[trigger] dslot(pf, k2)] != 0
            implies st@[dslot(pf, k2)] <= 2 && ent_ok(sv, k2, (st@[dslot(pf, k2)] - 1) as u8) by {
            lemma_dslot_bound(pf, k2);
            if dslot(pf, k2) == i {
                lemma_dslot_inj(pf, k, k2);
                assert(((fl + 1) - 1) as u8 == fl);
            } else {
                assert(st@[dslot(pf, k2)] == st0[dslot(pf, k2)]);
            }
        }
        assert forall|i2: int| 0 <= i2 < st0.len() && st0[i2] != 0 implies #[trigger] st@[i2] != 0 by {
            if i2 != i { assert(st@[i2] == st0[i2]); }
        }
    }
}

proof fn lemma_mask_bound(x: u64, m: u64)
    ensures (x & m) <= m,
{
    assert((x & m) <= m) by (bit_vector);
}

/// Entries before range `t` of partition `p`.
pub open spec fn psum(splits: Seq<SplitOut>, p: int, t: int) -> int
    decreases t,
{
    if t <= 0 { 0 } else { psum(splits, p, t - 1) + cnt(&splits[t - 1], p) }
}

proof fn lemma_psum_mono(splits: Seq<SplitOut>, p: int, t: int, u: int)
    requires 0 <= t <= u, forall|v: int| 0 <= v < u ==> #[trigger] cnt(&splits[v], p) >= 0,
    ensures psum(splits, p, t) <= psum(splits, p, u),
    decreases u - t,
{
    if t < u {
        lemma_psum_mono(splits, p, t, u - 1);
    }
}

/// The splits of the `nt` ranges of the `no` orders rows.
pub open spec fn splits_ok(splits: Seq<SplitOut>, sv: StoresView, f: &Filter, nt: int, pf: PartFn) -> bool {
    &&& splits.len() == nt
    &&& forall|t: int| 0 <= t < nt ==> #[trigger] split_ok(&splits[t], sv, f,
            split_at(n_o(sv), nt, t), split_at(n_o(sv), nt, t + 1), pf)
}

/// Every entry listed under partition `p` has an entry in the partition's table.
pub open spec fn entries_in(pt: &FPart, splits: Seq<SplitOut>, p: int, pf: PartFn) -> bool {
    forall|t: int, j: int| 0 <= t < splits.len() && 0 <= j < cnt(&splits[t], p) ==>
        has_entry_part(pt, pf, #[trigger] at(&splits[t], p, j))
}

/// The table of partition `p` from its `n` entries of all ranges: hashed, `ns` slots with `bmask + 1` home slots;
/// direct, `w` state bytes. The task allocates the table in `run`.
pub struct BuildTask {
    pub p: usize,
    pub nt: usize,
    pub pf: PartFn,
    pub filt: Arc<Filter>,
    pub splits: Arc<Vec<SplitOut>>,
    pub ns: usize,
    pub bmask: u64,
    pub w: usize,
    pub n: usize,
    pub sv: Ghost<StoresView>,
}

/// The table state of a build: hashed (with `e` of `n` entries in) or direct.
pub open spec fn build_inv(tk: Seq<i64>, ts: Seq<u8>, st: Seq<u8>, ns: int, bmask: u64, n: int, e: int, pf: PartFn, p: int,
    sv: StoresView) -> bool {
    &&& pf.direct ==> st.len() == wmask_of(pf.shift) as int + 1 && st_ok(st, pf, p, sv) && pf.shift < 64
    &&& !pf.direct ==> oa_ok(tk, ts, ns, bmask, sv) && ns == bmask as int + 1 + n && occ_n(ts, 0, ns) == e
}

impl WorkerTask for BuildTask {
    type Output = FPart;

    open spec fn pre(&self) -> bool {
        &&& 1 <= self.nt <= MAX_WORKERS
        &&& pf_ok(self.pf, ok(self.sv@))
        &&& self.p < pcount(self.pf.pbits)
        &&& splits_ok(self.splits@, self.sv@, &*self.filt, self.nt as int, self.pf)
        &&& self.n as int == psum(self.splits@, self.p as int, self.nt as int)
        &&& if self.pf.direct {
            self.w as int == wmask_of(self.pf.shift) as int + 1
        } else {
            self.ns == self.bmask as int + 1 + self.n
        }
    }

    open spec fn post(&self, out: FPart) -> bool {
        &&& fpart_ok(&out, self.pf, self.p as int, self.sv@)
        &&& entries_in(&out, self.splits@, self.p as int, self.pf)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.n as u64)
    }

    #[verifier::spinoff_prover]
    fn run(self) -> (out: FPart) {
        let BuildTask { p, nt, pf, filt, splits, ns, bmask, w, n, sv } = self;
        // the empty table: zero states (direct), or zero slot states and their keys (hashed)
        let mut st: Vec<u8> = if pf.direct { vec![0u8; w] } else { Vec::new() };
        let mut tk: Vec<i64> = if pf.direct { Vec::new() } else { vec![0i64; ns] };
        let mut ts: Vec<u8> = if pf.direct { Vec::new() } else { vec![0u8; ns] };
        let ghost sp = splits@;
        let ghost f = &*filt;
        let ghost no = n_o(sv@);
        let ghost np = pcount(pf.pbits);
        let mut e: usize = 0;
        let mut t: usize = 0;
        proof {
            assert forall|v: int| 0 <= v < nt implies #[trigger] cnt(&sp[v], p as int) >= 0 by {
                assert(split_ok(&sp[v], sv@, f, split_at(no, nt as int, v), split_at(no, nt as int, v + 1), pf));
                assert(sp[v].start@[p as int] <= sp[v].start@[p + 1]);
            }
            if pf.direct {
                assert forall|k: i64| in_range(pf, k) && part_key(pf, k) == p && st@[#[trigger] dslot(pf, k)] != 0
                    implies st@[dslot(pf, k)] <= 2 && ent_ok(sv@, k, (st@[dslot(pf, k)] - 1) as u8) by {
                    lemma_dslot_bound(pf, k);
                }
            } else {
                assert forall|s: int| 0 <= s < ns implies #[trigger] slot_ok(tk@, ts@, bmask, sv@, s) by {
                    assert(ts@[s] == 0);
                }
                assert forall|x: int| 0 <= x < ns implies !occ(ts@, x) by {
                    assert(ts@[x] == 0);
                }
                lemma_occ_zero(ts@, 0, ns as int);
            }
        }
        while t < nt
            invariant
                splits@ == sp, 1 <= nt <= MAX_WORKERS, pf_ok(pf, ok(sv@)), np == pcount(pf.pbits), f == &*filt,
                no == n_o(sv@), p < np, splits_ok(sp, sv@, f, nt as int, pf),
                n as int == psum(sp, p as int, nt as int),
                t <= nt, e as int == psum(sp, p as int, t as int), e <= n,
                forall|v: int| 0 <= v < nt ==> #[trigger] cnt(&sp[v], p as int) >= 0,
                build_inv(tk@, ts@, st@, ns as int, bmask, n as int, e as int, pf, p as int, sv@),
                forall|t2: int, j: int| 0 <= t2 < t && 0 <= j < cnt(&sp[t2], p as int) ==>
                    #[trigger] has_ent(tk@, ts@, ns as int, st@, pf, at(&sp[t2], p as int, j)),
            decreases nt - t,
        {
            let o = &splits[t];
            proof {
                assert(split_ok(&sp[t as int], sv@, f, split_at(no, nt as int, t as int),
                    split_at(no, nt as int, t + 1), pf));
                assert(o.start@[p as int] <= o.start@[p + 1] && o.start@[p + 1] <= o.start@[np]);
            }
            let s0 = o.start[p];
            let cn = o.start[p + 1] - s0;
            proof {
                lemma_psum_mono(sp, p as int, t + 1, nt as int);
            }
            let mut j: usize = 0;
            while j < cn
                invariant
                    splits@ == sp, 1 <= nt <= MAX_WORKERS, pf_ok(pf, ok(sv@)), np == pcount(pf.pbits), f == &*filt,
                    no == n_o(sv@), p < np, splits_ok(sp, sv@, f, nt as int, pf), t < nt,
                    *o == sp[t as int], cn == cnt(&sp[t as int], p as int), s0 == sp[t as int].start@[p as int],
                    s0 + cn <= sp[t as int].keys@.len(), sp[t as int].flags@.len() == sp[t as int].keys@.len(),
                    split_ok(&sp[t as int], sv@, f, split_at(no, nt as int, t as int), split_at(no, nt as int, t + 1), pf),
                    n as int == psum(sp, p as int, nt as int),
                    psum(sp, p as int, t + 1) <= n,
                    j <= cn, e as int == psum(sp, p as int, t as int) + j,
                    build_inv(tk@, ts@, st@, ns as int, bmask, n as int, e as int, pf, p as int, sv@),
                    forall|t2: int, j2: int| 0 <= t2 < t && 0 <= j2 < cnt(&sp[t2], p as int) ==>
                        #[trigger] has_ent(tk@, ts@, ns as int, st@, pf, at(&sp[t2], p as int, j2)),
                    forall|j2: int| 0 <= j2 < j ==>
                        #[trigger] has_ent(tk@, ts@, ns as int, st@, pf, at(&sp[t as int], p as int, j2)),
                decreases cn - j,
            {
                let k = o.keys[s0 + j];
                let fl = o.flags[s0 + j];
                proof {
                    assert(k == at(&sp[t as int], p as int, j as int));
                    assert(fl == atf(&sp[t as int], p as int, j as int));
                    assert(ent_ok(sv@, k, fl) && part_key(pf, k) == p);
                }
                let ghost (tk0, ts0, st0) = (tk@, ts@, st@);
                if pf.direct {
                    proof {
                        let r = choose|r: int| 0 <= r < ok(sv@).len() && ok(sv@)[r] == k;
                        assert(in_range(pf, ok(sv@)[r]));
                    }
                    direct_set(&mut st, pf, p, k, fl, sv);
                } else {
                    oa_insert(&mut tk, &mut ts, ns, bmask, k, fl, Ghost(e as int), Ghost(n as int), sv);
                }
                proof {
                    assert(grows(tk0, ts0, st0, tk@, ts@, st@, ns as int, pf));
                    assert(has_ent(tk@, ts@, ns as int, st@, pf, k));
                    assert forall|t2: int, j2: int| 0 <= t2 < t && 0 <= j2 < cnt(&sp[t2], p as int) implies
                        #[trigger] has_ent(tk@, ts@, ns as int, st@, pf, at(&sp[t2], p as int, j2)) by {
                        lemma_has_ent_mono(tk0, ts0, st0, tk@, ts@, st@, ns as int, pf, at(&sp[t2], p as int, j2));
                    }
                    assert forall|j2: int| 0 <= j2 < j + 1 implies
                        #[trigger] has_ent(tk@, ts@, ns as int, st@, pf, at(&sp[t as int], p as int, j2)) by {
                        if j2 < j {
                            lemma_has_ent_mono(tk0, ts0, st0, tk@, ts@, st@, ns as int, pf, at(&sp[t as int], p as int, j2));
                        }
                    }
                }
                e = e + 1;
                j = j + 1;
            }
            t = t + 1;
        }
        FPart { tk, ts, ns, bmask, st }
    }
}

// ------------------------------------------------------------------------------------------------ the index

pub struct FlagIdx {
    pub parts: Vec<FPart>,
    pub pf: PartFn,
    pub filt: Arc<Filter>,
}

/// Key `k` has an entry in its partition's table.
pub open spec fn has_entry(parts: Seq<FPart>, pf: PartFn, k: i64) -> bool {
    has_entry_part(&parts[part_key(pf, k)], pf, k)
}

pub open spec fn fidx_ok(h: &FlagIdx, sv: StoresView) -> bool {
    &&& filter_ok(&*h.filt)
    &&& pf_ok(h.pf, ok(sv))
    &&& h.parts@.len() == pcount(h.pf.pbits)
    &&& forall|p: int| 0 <= p < pcount(h.pf.pbits) ==> #[trigger] fpart_ok(&h.parts@[p], h.pf, p, sv)
    &&& forall|r: int| 0 <= r < n_o(sv) && passes(&*h.filt, ok(sv)[r]) ==> #[trigger] has_entry(h.parts@, h.pf, ok(sv)[r])
}

/// The order of key `k`: 0 or 1, its priority flag (1: high); 2: no order has the key; 3: unknown (the key does not
/// pass the filter).
pub fn flag_find(h: &FlagIdx, k: i64, Ghost(sv): Ghost<StoresView>) -> (r: u8)
    requires fidx_ok(h, sv),
    ensures
        r <= 3,
        r <= 1 ==> ent_ok(sv, k, r),
        r == 2 ==> !has_key(ok(sv), k),
        h.filt.full ==> r != 3,
    no_unwind
{
    let x = hmix_exec(k);
    if !passes_exec(&*h.filt, x, Ghost(k)) {
        return 3;
    }
    let pf = h.pf;
    if pf.direct {
        if k < pf.kmin || k > pf.kmax {
            proof {
                if has_key(ok(sv), k) {
                    let j = choose|j: int| 0 <= j < ok(sv).len() && ok(sv)[j] == k;
                    assert(in_range(pf, ok(sv)[j]));
                }
            }
            return 2;
        }
        let p = pkey_exec(pf, k, x);
        let pt = &h.parts[p];
        proof {
            assert(fpart_ok(&h.parts@[p as int], pf, p as int, sv));
            lemma_dslot_bound(pf, k);
        }
        let _len = pt.st.len();
        let i = dslot_exec(pf, k);
        let v = pt.st[i];
        if v == 0 {
            proof {
                if has_key(ok(sv), k) {
                    let j = choose|j: int| 0 <= j < ok(sv).len() && ok(sv)[j] == k;
                    assert(passes(&*h.filt, ok(sv)[j]));
                    assert(has_entry(h.parts@, pf, ok(sv)[j]));
                }
            }
            return 2;
        }
        proof {
            assert(st_ok(pt.st@, pf, p as int, sv));
            assert(v <= 2 && ent_ok(sv, k, (v - 1) as u8));
        }
        return v - 1;
    }
    let p = pkey_exec(pf, k, x);
    let pt = &h.parts[p];
    proof {
        assert(fpart_ok(&h.parts@[p as int], pf, p as int, sv));
        lemma_mask_bound(x, pt.bmask);
    }
    let ns = pt.ns;
    let mut s = (x & pt.bmask) as usize;
    let ghost hm = home(k, pt.bmask);
    proof { assert(s as int == hm); }
    while s < ns
        invariant
            oa_ok(pt.tk@, pt.ts@, pt.ns as int, pt.bmask, sv), ns == pt.ns, hm == home(k, pt.bmask), hm <= s <= ns,
            forall|x2: int| hm <= x2 < s ==> occ(pt.ts@, x2) && pt.tk@[x2] != k,
            fidx_ok(h, sv), passes(&*h.filt, k), pf == h.pf, !pf.direct, p as int == part_key(pf, k), p < h.parts@.len(),
            *pt == h.parts@[p as int],
        decreases ns - s,
    {
        let v = pt.ts[s];
        if v == 0 {
            proof {
                if has_key(ok(sv), k) {
                    let j = choose|j: int| 0 <= j < ok(sv).len() && ok(sv)[j] == k;
                    assert(passes(&*h.filt, ok(sv)[j]));
                    assert(has_entry(h.parts@, pf, ok(sv)[j]));
                    assert(h.parts@[p as int] == *pt);
                    let s2 = choose|s2: int| 0 <= s2 < pt.ns && occ(pt.ts@, s2) && #[trigger] pt.tk@[s2] == k;
                    assert(slot_ok(pt.tk@, pt.ts@, pt.bmask, sv, s2));
                    if s2 > s {
                        assert(occ(pt.ts@, s as int));
                    }
                }
            }
            return 2;
        }
        if pt.tk[s] == k {
            proof {
                assert(slot_ok(pt.tk@, pt.ts@, pt.bmask, sv, s as int));
            }
            return v - 1;
        }
        s = s + 1;
    }
    proof {
        if has_key(ok(sv), k) {
            let j = choose|j: int| 0 <= j < ok(sv).len() && ok(sv)[j] == k;
            assert(passes(&*h.filt, ok(sv)[j]));
            assert(has_entry(h.parts@, pf, ok(sv)[j]));
            assert(h.parts@[p as int] == *pt);
            let s2 = choose|s2: int| 0 <= s2 < pt.ns && occ(pt.ts@, s2) && #[trigger] pt.tk@[s2] == k;
            assert(slot_ok(pt.tk@, pt.ts@, pt.bmask, sv, s2));
        }
    }
    2
}

/// Range `t` of `nt` holds row `r`.
proof fn lemma_range_of(n: int, w: int, r: int) -> (t: int)
    requires 1 <= w, 0 <= r < n,
    ensures 0 <= t < w, split_at(n, w, t) <= r < split_at(n, w, t + 1),
{
    lemma_range_from(n, w, r, 0)
}

proof fn lemma_range_from(n: int, w: int, r: int, t0: int) -> (t: int)
    requires 1 <= w, 0 <= r < n, 0 <= t0 < w, split_at(n, w, t0) <= r,
    ensures 0 <= t < w, split_at(n, w, t) <= r < split_at(n, w, t + 1),
    decreases w - t0,
{
    lemma_split(n, w, t0);
    if r < split_at(n, w, t0 + 1) {
        t0
    } else {
        if t0 + 1 == w {
            assert(false);
            t0
        } else {
            lemma_range_from(n, w, r, t0 + 1)
        }
    }
}

/// Entries per hashed partition, about: a partition's table stays in the L2 cache while it is built.
pub const PART_ENTRIES: usize = 65536;

/// Key offsets per direct partition, at most: 1 MB of states.
pub const DIRECT_WIDTH: usize = 0x10_0000;

/// One more partition bit doubles the partitions.
proof fn lemma_pcount_double(b: u64)
    requires b < MAX_PBITS,
    ensures pcount((b + 1) as u64) == 2 * pcount(b),
{
}

/// Every task run on the calling thread, in task order (the serial path: one worker): the outputs of `fork_join`.
fn run_in_order<T: WorkerTask>(tasks: Vec<T>) -> (outs: Vec<T::Output>)
    requires forall|i: int| 0 <= i < tasks.len() ==> #[trigger] tasks@[i].pre(),
    ensures outs.len() == tasks.len(), forall|i: int| 0 <= i < tasks.len() ==> #[trigger] tasks@[i].post(outs@[i]),
{
    let ghost orig = tasks@;
    let n = tasks.len();
    // the tasks reversed, so that popping gives them in task order
    let mut tasks = tasks;
    let mut rev: Vec<T> = Vec::new();
    while tasks.len() > 0
        invariant
            n == orig.len(), tasks.len() + rev.len() == n, tasks@ == orig.subrange(0, tasks.len() as int),
            forall|i: int| 0 <= i < rev.len() ==> #[trigger] rev@[i] == orig[n - 1 - i],
        decreases tasks.len(),
    {
        let task = tasks.pop().unwrap();
        rev.push(task);
    }
    let mut outs: Vec<T::Output> = Vec::new();
    while rev.len() > 0
        invariant
            n == orig.len(), outs.len() + rev.len() == n,
            forall|i: int| 0 <= i < rev.len() ==> #[trigger] rev@[i] == orig[n - 1 - i],
            forall|i: int| 0 <= i < n ==> #[trigger] orig[i].pre(),
            forall|i: int| 0 <= i < outs.len() ==> #[trigger] orig[i].post(outs@[i]),
        decreases rev.len(),
    {
        let task = rev.pop().unwrap();
        proof { assert(task == orig[outs.len() as int]); }
        let o = task.run();
        outs.push(o);
    }
    outs
}

/// The tables of all partitions.
pub open spec fn parts_ok(ps: Seq<FPart>, np: int, pf: PartFn, sv: StoresView, sp: Seq<SplitOut>) -> bool {
    forall|q: int| 0 <= q < np ==> #[trigger] fpart_ok(&ps[q], pf, q, sv) && entries_in(&ps[q], sp, q, pf)
}

proof fn lemma_part_at(ps: Seq<FPart>, np: int, pf: PartFn, sv: StoresView, sp: Seq<SplitOut>, q: int)
    requires parts_ok(ps, np, pf, sv, sp), 0 <= q < np,
    ensures fpart_ok(&ps[q], pf, q, sv), entries_in(&ps[q], sp, q, pf),
{
    assert(fpart_ok(&ps[q], pf, q, sv) && entries_in(&ps[q], sp, q, pf));
}

/// A range's count of partition `p` is at most the range.
proof fn lemma_split_count(o: &SplitOut, sv: StoresView, f: &Filter, lo: int, hi: int, pf: PartFn, p: int)
    requires split_ok(o, sv, f, lo, hi, pf), 0 <= p < pcount(pf.pbits), lo <= hi,
    ensures 0 <= cnt(o, p) <= hi - lo,
{
    assert(cnt(o, p) == pc(ok(sv), f, pf, lo, hi, p));
    lemma_pc_bound(ok(sv), f, pf, lo, hi, p);
}

/// The partition function: direct over `[kmin, kmax]` when `direct` (every key of orders in that range), else hashed;
/// partitions: a power of two, at least `nw` (a power of two up to the tasks), about `PART_ENTRIES` entries
/// (hashed, `est` entries in all) or at most `DIRECT_WIDTH` offsets (direct) each, at most 2^MAX_PBITS.
pub fn choose_pf(direct: bool, kmin: i64, kmax: i64, est: usize, wbits: u64, Ghost(okey): Ghost<Seq<i64>>) -> (pf: PartFn)
    requires
        wbits <= 6,
        direct ==> kmin <= kmax && forall|r: int| 0 <= r < okey.len() ==> kmin <= #[trigger] okey[r] <= kmax,
    ensures pf_ok(pf, okey), pf.pbits >= wbits, pf.direct ==> direct,
{
    let mut pbits: u64 = wbits;
    let mut np: usize = 1;
    let mut b: u64 = 0;
    while b < wbits
        invariant b <= wbits <= 6, np == pcount(b),
        decreases wbits - b,
    {
        proof { lemma_pcount_double(b); }
        np = np * 2;
        b = b + 1;
    }
    if !direct {
        while pbits < MAX_PBITS && est / np > PART_ENTRIES
            invariant wbits <= pbits <= MAX_PBITS, np == pcount(pbits),
            decreases MAX_PBITS - pbits,
        {
            proof { lemma_pcount_double(pbits); }
            np = np * 2;
            pbits = pbits + 1;
        }
        return PartFn { direct: false, kmin: 0, kmax: 0, shift: 0, pbits };
    }
    let range = (kmax as i128 - kmin as i128) as u64;
    // the narrowest partitions (at most `DIRECT_WIDTH` offsets) that the partitions cover
    while pbits < MAX_PBITS && range / (np as u64) >= DIRECT_WIDTH as u64
        invariant wbits <= pbits <= MAX_PBITS, np == pcount(pbits), np >= 1,
        decreases MAX_PBITS - pbits,
    {
        proof { lemma_pcount_double(pbits); }
        np = np * 2;
        pbits = pbits + 1;
    }
    let mut shift: u64 = 0;
    while shift < 63 && (range >> shift) >= np as u64
        invariant shift <= 63,
        decreases 63 - shift,
    {
        shift = shift + 1;
    }
    if (range >> shift) >= np as u64 || shift > 40 {
        return PartFn { direct: false, kmin: 0, kmax: 0, shift: 0, pbits };
    }
    let pf = PartFn { direct: true, kmin, kmax, shift, pbits };
    proof {
        assert(koff(pf, kmax) == range);
        assert forall|r: int| 0 <= r < okey.len() implies #[trigger] in_range(pf, okey[r]) by {
            assert(kmin <= okey[r] <= kmax);
        }
    }
    pf
}

/// Doubling a power of two.
proof fn lemma_shl_step(i: u64)
    requires i < 63,
    ensures (1u64 << ((i + 1) as u64)) as int == 2 * (1u64 << i) as int,
{
    assert((1u64 << ((i + 1) as u64)) == 2 * (1u64 << i)) by (bit_vector) requires i < 63;
}

/// `2^s` as a `usize`, when it fits.
pub fn pow2_usize(s: u64) -> (r: Option<usize>)
    requires s < 64,
    ensures r matches Some(w) ==> w as int == (1u64 << s) as int,
{
    let mut w: usize = 1;
    let mut i: u64 = 0;
    proof { assert((1u64 << 0u64) == 1) by (bit_vector); }
    while i < s
        invariant i <= s < 64, w as int == (1u64 << i) as int,
        decreases s - i,
    {
        if w > usize::MAX / 2 {
            return None;
        }
        proof { lemma_shl_step(i); }
        w = w * 2;
        i = i + 1;
    }
    Some(w)
}

/// The flag index of the orders rows whose key passes `filt`, partitioned by `pf`, with `nt` tasks.
#[verifier::rlimit(400)]
#[verifier::spinoff_prover]
pub fn build_fidx(c: Cols, filt: Arc<Filter>, pf: PartFn, w: usize, nt: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<FlagIdx, WorkerFailure>)
    requires
        cols_ok(c, sv), filter_ok(&*filt), pf_ok(pf, ok(sv)), 1 <= nt <= MAX_WORKERS,
        pf.direct ==> w as int == wmask_of(pf.shift) as int + 1,
    ensures r matches Ok(h) ==> fidx_ok(&h, sv) && h.filt.full == filt.full,
{
    let no = c.no;
    let okey = c.okey;
    let _npo = c.poff.len();
    proof { assert(c.poff@.len() == no + 1); }
    let pbits = pf.pbits;
    let mut np: usize = 1;
    let mut b: u64 = 0;
    while b < pbits
        invariant b <= pbits, pbits <= MAX_PBITS, np == pcount(b),
        decreases pbits - b,
    {
        proof { lemma_pcount_double(b); }
        np = np * 2;
        b = b + 1;
    }
    let ghost okv = okey@;
    let ghost f = &*filt;
    // 1. the partition counts of each range; with a filter, also its passing rows, in lists of about the expected
    //    passing rows and a margin: a row passes by chance with about the square of the share of set bits, and a
    //    listed key sets two bits (so at most one listed key per set bit); only when each part is at most 1/8
    let (den, sb) = if filt.full { (1usize, 0usize) } else { bits_per_set(&*filt) };
    let mut dk: usize = 1;
    if sb + 1 <= no {
        let q = no / (sb + 1);
        if q >= 1 {
            dk = q;
        }
    }
    let mut ctasks: Vec<CountTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            okey@ == okv, okv == ok(sv), okv.len() == no, no == c.no, 1 <= nt <= MAX_WORKERS, pf_ok(pf, okv), pbits == pf.pbits, pbits <= MAX_PBITS,
            np == pcount(pbits), t <= nt, f == &*filt, filter_ok(f), den >= 1, dk >= 1,
            ctasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] ctasks@[u]).pre() && ctasks@[u].okey@ == okv
                && ctasks@[u].lo == split_at(no as int, nt as int, u) && ctasks@[u].hi == split_at(no as int, nt as int, u + 1)
                && ctasks@[u].pf == pf && &*ctasks@[u].filt == f,
        decreases nt - t,
    {
        proof { lemma_split(no as int, nt as int, t as int); }
        let lo = t * (no / nt) + if t < no % nt { t } else { no % nt };
        let hi = lo + no / nt + if t < no % nt { 1usize } else { 0usize };
        let rows = hi - lo;
        let e1 = rows / den / den;
        let e2 = rows / dk;
        let list = !filt.full && rows <= 0xFFFF_FFFF && e1 <= rows / 8 && e2 <= rows / 8;
        let mut cap: usize = 0;
        if list {
            let e = e1 + e2;
            proof { assert(e <= rows) by (nonlinear_arith) requires e == e1 + e2, e1 <= rows / 8, e2 <= rows / 8; }
            cap = if e / 4 + 1024 <= rows - e { e + e / 4 + 1024 } else { rows };
        }
        ctasks.push(CountTask { okey, no, lo, hi, pf, filt: Arc::clone(&filt), np, list, cap });
        t = t + 1;
    }
    let ghost ctasks0 = ctasks@;
    let hists = if nt == 1 {
        let task = ctasks.pop().unwrap();
        proof { assert(task == ctasks0[0]); }
        let o = task.run();
        let mut v: Vec<CountOut> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, ctasks) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        }
    };
    proof {
        assert forall|u: int| 0 <= u < nt implies (#[trigger] hists@[u]).hist@.len() == np
            && (forall|p: int| 0 <= p < np ==> #[trigger] hists@[u].hist@[p] as int
                == pc(okv, f, pf, split_at(no as int, nt as int, u), split_at(no as int, nt as int, u + 1), p))
            && (hists@[u].full ==> list_ok(hists@[u].rs@, hists@[u].ks@, hists@[u].n as int, okv, f,
                split_at(no as int, nt as int, u), split_at(no as int, nt as int, u + 1))) by {
            assert(ctasks0[u].post(hists@[u]));
            assert(ctasks0[u].pre() && ctasks0[u].okey@ == okv && ctasks0[u].lo == split_at(no as int, nt as int, u)
                && ctasks0[u].hi == split_at(no as int, nt as int, u + 1) && ctasks0[u].pf == pf);
        }
    }
    let ghost hv = hists@;
    let hists = Arc::new(hists);
    proof { assert(hists@ == hv); }
    // 2. per range: the partition offsets and the entries sorted by partition
    let mut stasks: Vec<ScatterTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            okey@ == okv, okv == ok(sv), okv.len() == no, no == c.no, cols_ok(c, sv), 1 <= nt <= MAX_WORKERS,
            pf_ok(pf, okv), pbits == pf.pbits, pbits <= MAX_PBITS, np == pcount(pbits), t <= nt, f == &*filt, filter_ok(f),
            hists@.len() == nt,
            forall|u: int| 0 <= u < nt ==> (#[trigger] hists@[u]).hist@.len() == np
                && (forall|p: int| 0 <= p < np ==> #[trigger] hists@[u].hist@[p] as int
                    == pc(okv, f, pf, split_at(no as int, nt as int, u), split_at(no as int, nt as int, u + 1), p))
                && (hists@[u].full ==> list_ok(hists@[u].rs@, hists@[u].ks@, hists@[u].n as int, okv, f,
                    split_at(no as int, nt as int, u), split_at(no as int, nt as int, u + 1))),
            stasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] stasks@[u]).pre() && stasks@[u].sv@ == sv
                && stasks@[u].lo == split_at(no as int, nt as int, u) && stasks@[u].hi == split_at(no as int, nt as int, u + 1)
                && stasks@[u].pf == pf && &*stasks@[u].filt == f,
        decreases nt - t,
    {
        proof { lemma_split(no as int, nt as int, t as int); }
        let lo = t * (no / nt) + if t < no % nt { t } else { no % nt };
        let hi = lo + no / nt + if t < no % nt { 1usize } else { 0usize };
        let h = &hists[t].hist;
        let ghost (glo, ghi) = (lo as int, hi as int);
        proof {
            assert(hists@[t as int].hist@.len() == np);
            assert forall|q: int| 0 <= q < np implies #[trigger] h@[q] as int == pc(okv, f, pf, glo, ghi, q) by {
                assert(hists@[t as int].hist@[q] as int == pc(okv, f, pf, glo, ghi, q));
            }
        }
        let mut start: Vec<usize> = Vec::new();
        start.push(0);
        let mut acc: usize = 0;
        let mut p: usize = 0;
        proof { lemma_pcs_all(okv, f, pf, glo, ghi); }
        while p < np
            invariant
                h@.len() == np, np == pcount(pbits), pf_ok(pf, okv), pbits == pf.pbits, pbits <= MAX_PBITS, p <= np, 0 <= glo <= ghi,
                forall|q: int| 0 <= q < np ==> #[trigger] h@[q] as int == pc(okv, f, pf, glo, ghi, q),
                pcs(okv, f, pf, glo, ghi, np as int) <= ghi - glo, ghi <= usize::MAX,
                start@.len() == p + 1, start@[0] == 0, acc as int == pcs(okv, f, pf, glo, ghi, p as int),
                start@[p as int] == acc,
                forall|q: int| 0 <= q < p ==> #[trigger] start@[q + 1] - start@[q] == pc(okv, f, pf, glo, ghi, q),
                forall|a: int, b: int| 0 <= a <= b <= p ==> #[trigger] start@[a] <= #[trigger] start@[b],
            decreases np - p,
        {
            proof {
                lemma_pcs_mono(okv, f, pf, glo, ghi, p + 1, np as int);
                lemma_pc_bound(okv, f, pf, glo, ghi, p as int);
                assert(pcs(okv, f, pf, glo, ghi, p + 1) == pcs(okv, f, pf, glo, ghi, p as int) + pc(okv, f, pf, glo, ghi, p as int));
                assert(h@[p as int] as int == pc(okv, f, pf, glo, ghi, p as int));
                assert(acc + h@[p as int] <= ghi - glo);
            }
            let ghost s0 = start@;
            acc = acc + h[p];
            start.push(acc);
            proof {
                assert forall|q: int| 0 <= q < p + 1 implies #[trigger] start@[q + 1] - start@[q] == pc(okv, f, pf, glo, ghi, q) by {
                    if q < p { assert(start@[q + 1] == s0[q + 1] && start@[q] == s0[q]); }
                }
                assert forall|a: int, b: int| 0 <= a <= b <= p + 1 implies #[trigger] start@[a] <= #[trigger] start@[b] by {
                    if b <= p { assert(start@[a] == s0[a] && start@[b] == s0[b]); }
                    else if a <= p { assert(start@[a] == s0[a]); assert(s0[a] <= s0[p as int]); }
                }
            }
            p = p + 1;
        }
        proof {
            assert(starts_ok(start@, np as int, acc as int));
        }
        stasks.push(ScatterTask { c, lo, hi, pf, filt: Arc::clone(&filt), start, total: acc, np, cl: Arc::clone(&hists), t,
            sv: Ghost(sv) });
        t = t + 1;
    }
    let ghost stasks0 = stasks@;
    let outs = if nt == 1 {
        let task = stasks.pop().unwrap();
        proof { assert(task == stasks0[0]); }
        let o = task.run();
        let mut v: Vec<SplitOut> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, stasks) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        }
    };
    proof {
        assert forall|u: int| 0 <= u < nt implies #[trigger] split_ok(&outs@[u], sv, f,
            split_at(no as int, nt as int, u), split_at(no as int, nt as int, u + 1), pf) by {
            assert(stasks0[u].post(outs@[u]));
        }
    }
    let ghost sp = outs@;
    let splits = Arc::new(outs);
    // 3. the table of each partition: one task per partition, all in one fork_join (the pool runs at most the call's
    //    worker count of them at a time); one worker builds them on the calling thread, in order
    let mut btasks: Vec<BuildTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            okv == ok(sv), okv.len() == no, no == c.no, no < usize::MAX,
            pf.direct ==> w as int == wmask_of(pf.shift) as int + 1, 1 <= nt <= MAX_WORKERS, pf_ok(pf, okv), pbits == pf.pbits, pbits <= MAX_PBITS, np == pcount(pbits),
            p <= np, f == &*filt,
            splits@ == sp, splits_ok(sp, sv, f, nt as int, pf),
            btasks@.len() == p,
            forall|u: int| 0 <= u < p ==> (#[trigger] btasks@[u]).pre() && btasks@[u].sv@ == sv
                && btasks@[u].p == u && btasks@[u].splits@ == sp && btasks@[u].nt == nt && btasks@[u].pf == pf,
        decreases np - p,
    {
        // the entries of partition p
        let mut n: usize = 0;
        let mut t: usize = 0;
        while t < nt
            invariant
                okv == ok(sv), okv.len() == no, no == c.no, no < usize::MAX, no == n_o(sv), 1 <= nt <= MAX_WORKERS, pf_ok(pf, okv), pbits == pf.pbits, pbits <= MAX_PBITS, np == pcount(pbits),
                p < np, t <= nt, f == &*filt,
                splits@ == sp, splits_ok(sp, sv, f, nt as int, pf),
                n as int == psum(sp, p as int, t as int), n <= split_at(no as int, nt as int, t as int),
            decreases nt - t,
        {
            proof {
                lemma_split(no as int, nt as int, t as int);
                assert(split_ok(&sp[t as int], sv, f, split_at(no as int, nt as int, t as int),
                    split_at(no as int, nt as int, t + 1), pf));
                lemma_split_count(&sp[t as int], sv, f, split_at(no as int, nt as int, t as int),
                    split_at(no as int, nt as int, t + 1), pf, p as int);
            }
            let o = &splits[t];
            n = n + (o.start[p + 1] - o.start[p]);
            t = t + 1;
        }
        proof { lemma_split(no as int, nt as int, 0); }
        if pf.direct {
            btasks.push(BuildTask { p, nt, pf, filt: Arc::clone(&filt), splits: Arc::clone(&splits), ns: 0, bmask: 0, w, n,
                sv: Ghost(sv) });
        } else {
            // home slots: a power of two at least 1.25 n (at most 2^30); then n more slots, so that every
            // search ends inside the table
            let mut nb: usize = 1;
            if n <= usize::MAX - 0x4000_0001 {
                let target = if n > 0x2000_0000 { 0x4000_0000 } else { n + n / 4 };
                while nb < target && nb <= 0x2000_0000
                    invariant 1 <= nb <= 0x4000_0000,
                    decreases 0x4000_0000 - nb,
                {
                    nb = nb * 2;
                }
            }
            let ns = nb + n;
            btasks.push(BuildTask { p, nt, pf, filt: Arc::clone(&filt), splits: Arc::clone(&splits), ns,
                bmask: (nb - 1) as u64, w: 0, n, sv: Ghost(sv) });
        }
        p = p + 1;
    }
    let ghost btasks0 = btasks@;
    let parts = if nt == 1 {
        run_in_order(btasks)
    } else {
        match fork_join(dispatch, btasks) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        }
    };
    let ghost ps = parts@;
    proof {
        assert forall|q: int| 0 <= q < np implies #[trigger] fpart_ok(&ps[q], pf, q, sv) && entries_in(&ps[q], sp, q, pf) by {
            assert(btasks0[q].post(ps[q]));
        }
        assert(parts_ok(ps, np as int, pf, sv, sp));
    }
    let h = FlagIdx { parts, pf, filt };
    proof {
        assert forall|r: int| 0 <= r < n_o(sv) && passes(&*h.filt, ok(sv)[r]) implies #[trigger] has_entry(ps, pf, ok(sv)[r]) by {
            let q = prow(okv, pf, r);
            lemma_row_part(pf, okv, r);
            let t = lemma_range_of(no as int, nt as int, r);
            let o = sp[t];
            assert(split_ok(&o, sv, f, split_at(no as int, nt as int, t), split_at(no as int, nt as int, t + 1), pf));
            assert(listed(&o, okv, pf, r));
            let j = choose|j: int| 0 <= j < cnt(&o, q) && #[trigger] at(&o, q, j) == okv[r];
            assert(0 <= q < np);
            lemma_part_at(ps, np as int, pf, sv, sp, q);
            assert(0 <= t < sp.len() && 0 <= j < cnt(&sp[t], q));
            assert(at(&sp[t], q, j) == okv[r]);
            assert(has_entry_part(&ps[q], pf, at(&sp[t], q, j)));
        }
    }
    Ok(h)
}


} // verus!
