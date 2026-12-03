//! The keys whose value sum exceeds a threshold over a key column made of two segments in ascending runs: a prefix
//! `0..p` and a tail `p..n` (for example rows appended after a sorted bulk load, or a second sorted load). The
//! prefix's keys over the threshold come from a run scan of the prefix; every key of the tail with its tail sum
//! from a run scan of the tail; the prefix sums of the tail's keys from galloping searches in the prefix, once its
//! order is checked (`sortsum`); then a tail key's total is its prefix sum plus its tail sum, and a prefix key over
//! the threshold that the tail does not hold is an answer as it is. The split `p` is the column's first descent
//! (found by the caller's run scan) or the start of the longest ascending suffix; the tail has at most
//! `n / TAIL_PART` rows. The split is only a choice of work: every fact is checked. A column that is
//! not of this shape ends `Unsorted` (fast: the prefix scan stops at its first descent). General: no query, table
//! or column is named.
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::common::keysum::*;
use crate::agent::common::runscan::*;
use crate::agent::common::runplan::*;
use crate::agent::common::sortsum::*;

verus! {

/// Most tail rows: `n / TAIL_PART` of `n` (a longer tail takes the order-independent path).
pub const TAIL_PART: usize = 8;

/// A threshold below every key sum of a column of fewer than 2^64 rows of values within `val_bound` (-2^120).
pub const ALL_KEYS: i128 = -0x0100_0000_0000_0000_0000_0000_0000_0000;

/// The start of the longest ascending suffix of `keys` (of `n >= 1` rows), stopping once it is longer than
/// `n / TAIL_PART` rows.
fn tail_start(keys: &'static [i64], n: usize) -> (p: usize)
    requires keys@.len() == n, n >= 1,
    ensures p < n,
{
    let limit = n / TAIL_PART;
    let mut p = n - 1;
    while p > 0 && n - p <= limit && keys[p - 1] <= keys[p]
        invariant p < n, n == keys@.len(),
        decreases p,
    {
        p = p - 1;
    }
    p
}

/// Move `j` past the entries of the strictly ascending `hs` below `k` (every entry before `j` is below `k`), and
/// whether `hs` has an entry of key `k`: a step of a merge of two ascending key lists.
fn advance(hs: &Vec<Hit>, j: usize, k: i64) -> (r: (usize, bool))
    requires hits_ascending(hs@), j <= hs@.len(), forall|x: int| 0 <= x < j ==> #[trigger] hs@[x].key < k,
    ensures
        j <= r.0 <= hs@.len(), forall|x: int| 0 <= x < r.0 ==> #[trigger] hs@[x].key < k,
        r.1 == has_hit(hs@, k),
{
    let n = hs.len();
    let mut j = j;
    while j < n && hs[j].key < k
        invariant j <= n, n == hs@.len(), forall|x: int| 0 <= x < j ==> #[trigger] hs@[x].key < k,
        decreases n - j,
    {
        j = j + 1;
    }
    let found = j < n && hs[j].key == k;
    proof {
        if found {
            assert(hs@[j as int].key == k);
        } else if has_hit(hs@, k) {
            let t = choose|t: int| 0 <= t < hs@.len() && #[trigger] hs@[t].key == k;
            if t >= j {
                assert(j < n);
                if t > j { assert(hs@[j as int].key < hs@[t].key); }
            }
        }
    }
    (j, found)
}

/// An exact answer over rows `0..p` read again from columns that agree on those rows.
proof fn lemma_exact_frame(k1: Seq<i64>, v1: Seq<i128>, k2: Seq<i64>, v2: Seq<i128>, thr: int, p: int, hs: Seq<Hit>)
    requires
        0 <= p, forall|j: int| 0 <= j < p ==> k1[j] == k2[j] && v1[j] == v2[j],
        hits_exact(k1, v1, thr, 0, p, hs),
    ensures hits_exact(k2, v2, thr, 0, p, hs),
{
    assert forall|t: int| 0 <= t < hs.len() implies {
        &&& (#[trigger] hs[t]).sum as int == ksum(k2, v2, hs[t].key, 0, p)
        &&& hs[t].sum > thr
        &&& kcount(k2, hs[t].key, 0, p) > 0
    } by {
        lemma_k_frame(k1, v1, k2, v2, hs[t].key, 0, p);
    }
    assert forall|v: i64| kcount(k2, v, 0, p) > 0 && ksum(k2, v2, v, 0, p) > thr implies #[trigger] has_hit(hs, v) by {
        lemma_k_frame(k1, v1, k2, v2, v, 0, p);
    }
}

/// Key sums of a range read again at an offset.
proof fn lemma_k_shift(k1: Seq<i64>, v1: Seq<i128>, k2: Seq<i64>, v2: Seq<i128>, off: int, v: i64, lo: int, hi: int)
    requires lo <= hi, forall|j: int| lo <= j < hi ==> k1[j] == k2[j + off] && v1[j] == v2[j + off],
    ensures
        ksum(k1, v1, v, lo, hi) == ksum(k2, v2, v, lo + off, hi + off),
        kcount(k1, v, lo, hi) == kcount(k2, v, lo + off, hi + off),
    decreases hi - lo,
{
    if hi > lo {
        lemma_k_shift(k1, v1, k2, v2, off, v, lo, hi - 1);
        assert(hi + off - 1 == (hi - 1) + off);
    }
}

/// A key's sum and count over the column are those over the prefix slice plus those over the tail slice.
proof fn lemma_segments(keys: Seq<i64>, vals: Seq<i128>, p: int, n: int, v: i64)
    requires 0 <= p <= n, keys.len() == n, vals.len() == n,
    ensures
        ksum(keys, vals, v, 0, n) == ksum(keys.subrange(0, p), vals.subrange(0, p), v, 0, p)
            + ksum(keys.subrange(p, n), vals.subrange(p, n), v, 0, n - p),
        kcount(keys, v, 0, n) == kcount(keys.subrange(0, p), v, 0, p) + kcount(keys.subrange(p, n), v, 0, n - p),
{
    lemma_k_split(keys, vals, v, 0, p, n);
    lemma_k_frame(keys.subrange(0, p), vals.subrange(0, p), keys, vals, v, 0, p);
    lemma_k_shift(keys.subrange(p, n), vals.subrange(p, n), keys, vals, p, v, 0, n - p);
}

/// Every key of a column of at most 2^64 rows has a sum above `ALL_KEYS`; an absent key has sum 0.
proof fn lemma_all_keys(keys: Seq<i64>, vals: Seq<i128>, v: i64, n: int)
    requires 0 <= n <= 0xFFFF_FFFF_FFFF_FFFF, keys.len() == n, vals.len() == n, vals_bounded(vals),
    ensures
        ksum(keys, vals, v, 0, n) > ALL_KEYS,
        kcount(keys, v, 0, n) == 0 ==> ksum(keys, vals, v, 0, n) == 0,
        -(n * val_bound()) <= ksum(keys, vals, v, 0, n) <= n * val_bound(),
{
    lemma_k_bound(keys, vals, v, 0, n, val_bound());
    let c = kcount(keys, v, 0, n) as int;
    assert(c * val_bound() <= n * val_bound()) by (nonlinear_arith) requires 0 <= c <= n;
    assert(n * val_bound() < 0x0100_0000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
        requires 0 <= n <= 0xFFFF_FFFF_FFFF_FFFF;
    if c == 0 {
        assert(c * val_bound() == 0);
    }
}

/// Some entry `x < upto` of `hs` has key `k`.
pub open spec fn key_in(hs: Seq<Hit>, upto: int, k: i64) -> bool {
    exists|x: int| 0 <= x < upto && #[trigger] hs[x].key == k
}

/// The merged answer so far: entries `out` are distinct keys of the column with their sums over the threshold.
pub open spec fn merged_ok(keys: Seq<i64>, vals: Seq<i128>, thr: int, n: int, out: Seq<Hit>) -> bool {
    &&& hits_distinct(out)
    &&& hits_sound(keys, vals, thr, 0, n, out)
}

/// The two-segment answer (see the module header): `Hits` is the exact answer over the column; `Unsorted` when the
/// column is not of this shape, `Full` when the prefix holds more than `max_keys` answer keys. `prefix`: the exact
/// answer over the rows before the column's first descent, when a run scan of the whole column found it (the split
/// is then that descent); else the split is the start of the longest ascending suffix and the prefix is scanned.
pub fn two_segment_hits(keys: &'static [i64], vals: &'static [i128], n: usize, thr: i128, workers: usize, max_keys: usize,
    prefix: Option<(Vec<Hit>, usize)>, dispatch: &mut Dispatch) -> (r: Result<RunsResult, WorkerFailure>)
    requires
        keys@.len() == n, vals@.len() == n, vals_bounded(vals@), 1 <= workers <= MAX_WORKERS,
        prefix matches Some(pp) ==> 0 < pp.1 < n && hits_exact(keys@, vals@, thr as int, 0, pp.1 as int, pp.0@),
    ensures r matches Ok(RunsResult::Hits(hs)) ==> hits_all(keys@, vals@, thr as int, 0, n as int, hs@),
{
    let (ph, p) = match prefix {
        Some(pp) => {
            let (h, p) = pp;
            if n - p > n / TAIL_PART {
                return Ok(RunsResult::Unsorted);
            }
            let ghost pk = keys@.subrange(0, p as int);
            let ghost pv = vals@.subrange(0, p as int);
            proof {
                lemma_exact_frame(keys@, vals@, pk, pv, thr as int, p as int, h@);
            }
            (h, p)
        },
        None => {
            if n < 2 {
                return Ok(RunsResult::Unsorted);
            }
            let p = tail_start(keys, n);
            if p == 0 || n - p > n / TAIL_PART {
                return Ok(RunsResult::Unsorted);
            }
            let pk = slice_subrange(keys, 0, p);
            let pv = slice_subrange(vals, 0, p);
            proof {
                assert forall|j: int| 0 <= j < pv@.len() implies -val_bound() <= #[trigger] pv@[j] <= val_bound() by {
                    assert(pv@[j] == vals@[j]);
                }
            }
            // the prefix's keys over the threshold (stops at the prefix's first descent)
            let h = match scan_runs_sized(pk, pv, p, thr, workers, max_keys, dispatch) {
                Ok(RunsResult::Hits(h)) => h,
                Ok(RunsResult::Full(f, sc)) => { return Ok(RunsResult::Full(f, sc)); },
                Ok(_) => { return Ok(RunsResult::Unsorted); },
                Err(e) => { return Err(e); },
            };
            (h, p)
        },
    };
    let m = n - p;
    let pk = slice_subrange(keys, 0, p);
    let pv = slice_subrange(vals, 0, p);
    let tk = slice_subrange(keys, p, n);
    let tv = slice_subrange(vals, p, n);
    proof {
        assert forall|j: int| 0 <= j < pv@.len() implies -val_bound() <= #[trigger] pv@[j] <= val_bound() by {
            assert(pv@[j] == vals@[j]);
        }
        assert forall|j: int| 0 <= j < tv@.len() implies -val_bound() <= #[trigger] tv@[j] <= val_bound() by {
            assert(tv@[j] == vals@[p + j]);
        }
    }
    // every key of the tail with its tail sum
    let th = match scan_runs(tk, tv, m, ALL_KEYS, workers, 0, true, dispatch) {
        Ok(RunsResult::Hits(h)) => h,
        Ok(_) => { return Ok(RunsResult::Unsorted); },
        Err(e) => { return Err(e); },
    };
    // the prefix sums of the tail's keys
    match check_sorted(pk, p, workers, dispatch) {
        Ok(true) => {},
        Ok(false) => { return Ok(RunsResult::Unsorted); },
        Err(e) => { return Err(e); },
    }
    let ps = key_sums(pk, pv, p, &th, workers, dispatch)?;
    let ghost (kk, vv) = (keys@, vals@);
    let ghost (pkk, pvv, tkk, tvv) = (pk@, pv@, tk@, tv@);
    proof {
        assert(pkk == kk.subrange(0, p as int) && pvv == vv.subrange(0, p as int));
        assert(tkk == kk.subrange(p as int, n as int) && tvv == vv.subrange(p as int, n as int));
    }
    // a key is in the tail exactly when the tail has a row of it
    assert forall|v: i64| #[trigger] has_hit(th@, v) == (kcount(tkk, v, 0, m as int) > 0) by {
        lemma_all_keys(tkk, tvv, v, m as int);
        if has_hit(th@, v) {
            let t = choose|t: int| 0 <= t < th@.len() && #[trigger] th@[t].key == v;
            assert(hits_sound(tkk, tvv, ALL_KEYS as int, 0, m as int, th@));
            assert(kcount(tkk, th@[t].key, 0, m as int) > 0);
        }
    }
    // the prefix's answers that the tail does not hold
    let room = if ph.len() <= usize::MAX - th.len() { ph.len() + th.len() } else { ph.len() };
    let mut out: Vec<Hit> = Vec::with_capacity(room);
    let nph = ph.len();
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < nph
        invariant
            i <= nph, nph == ph@.len(), j <= th@.len(),
            i < nph ==> forall|x: int| 0 <= x < j ==> #[trigger] th@[x].key < ph@[i as int].key, p < n, m == n - p, kk.len() == n, vv.len() == n, vals_bounded(vv),
            pkk == kk.subrange(0, p as int), pvv == vv.subrange(0, p as int),
            tkk == kk.subrange(p as int, n as int), tvv == vv.subrange(p as int, n as int),
            hits_exact(pkk, pvv, thr as int, 0, p as int, ph@),
            hits_ascending(th@),
            forall|v: i64| #[trigger] has_hit(th@, v) == (kcount(tkk, v, 0, m as int) > 0),
            merged_ok(kk, vv, thr as int, n as int, out@),
            forall|t: int| 0 <= t < out@.len() ==> !has_hit(th@, (#[trigger] out@[t]).key),
            forall|t: int| 0 <= t < out@.len() ==> key_in(ph@, i as int, (#[trigger] out@[t]).key),
            forall|i2: int| 0 <= i2 < i && !has_hit(th@, #[trigger] ph@[i2].key) ==> has_hit(out@, ph@[i2].key),
        decreases nph - i,
    {
        let h = ph[i];
        let (j2, in_tail) = advance(&th, j, h.key);
        j = j2;
        proof {
            assert(ph@[i as int] == h);
            if i + 1 < nph {
                assert(h.key < ph@[i + 1].key);
            }
        }
        if !in_tail {
            proof {
                lemma_segments(kk, vv, p as int, n as int, h.key);
                lemma_all_keys(tkk, tvv, h.key, m as int);
                assert(hits_sound(pkk, pvv, thr as int, 0, p as int, ph@));
                assert(ph@[i as int] == h);
                assert(h.sum as int == ksum(pkk, pvv, h.key, 0, p as int));
            }
            let ghost o0 = out@;
            out.push(h);
            proof {
                assert(out@[o0.len() as int] == h);
                assert forall|a: int, b: int| 0 <= a < b < out@.len() implies out@[a].key != out@[b].key by {
                    if b == o0.len() {
                        assert(out@[a] == o0[a]);
                        let i2 = choose|i2: int| 0 <= i2 < i && #[trigger] ph@[i2].key == o0[a].key;
                        assert(ph@[i2].key < ph@[i as int].key);
                    } else {
                        assert(out@[a] == o0[a] && out@[b] == o0[b]);
                    }
                }
                assert forall|t: int| 0 <= t < out@.len() implies
                    (#[trigger] out@[t]).sum as int == ksum(kk, vv, out@[t].key, 0, n as int) && out@[t].sum > thr
                        && kcount(kk, out@[t].key, 0, n as int) > 0 by {
                    if t < o0.len() { assert(out@[t] == o0[t]); }
                }
                assert forall|t: int| 0 <= t < out@.len() implies !has_hit(th@, (#[trigger] out@[t]).key) by {
                    if t < o0.len() { assert(out@[t] == o0[t]); }
                }
                assert forall|t: int| 0 <= t < out@.len() implies key_in(ph@, i + 1, (#[trigger] out@[t]).key) by {
                    if t < o0.len() {
                        assert(out@[t] == o0[t]);
                        let i2 = choose|i2: int| 0 <= i2 < i && #[trigger] ph@[i2].key == o0[t].key;
                        assert(ph@[i2].key == out@[t].key);
                    } else {
                        assert(ph@[i as int].key == out@[t].key);
                    }
                }
                assert forall|i2: int| 0 <= i2 < i + 1 && !has_hit(th@, #[trigger] ph@[i2].key) implies has_hit(out@, ph@[i2].key) by {
                    if i2 < i {
                        let t = choose|t: int| 0 <= t < o0.len() && #[trigger] o0[t].key == ph@[i2].key;
                        assert(out@[t] == o0[t]);
                    } else {
                        assert(out@[o0.len() as int].key == ph@[i2].key);
                    }
                }
            }
        } else {
            proof {
                assert forall|t: int| 0 <= t < out@.len() implies key_in(ph@, i + 1, (#[trigger] out@[t]).key) by {
                    let i2 = choose|i2: int| 0 <= i2 < i && #[trigger] ph@[i2].key == out@[t].key;
                    assert(ph@[i2].key == out@[t].key);
                }
            }
        }
        i = i + 1;
    }
    // the tail's keys with their totals over the threshold
    let nth = th.len();
    let mut e: usize = 0;
    while e < nth
        invariant
            e <= nth, nth == th@.len(), ps@.len() == nth, p < n, m == n - p, kk.len() == n, vv.len() == n, vals_bounded(vv),
            pkk == kk.subrange(0, p as int), pvv == vv.subrange(0, p as int),
            tkk == kk.subrange(p as int, n as int), tvv == vv.subrange(p as int, n as int),
            hits_exact(pkk, pvv, thr as int, 0, p as int, ph@),
            hits_exact(tkk, tvv, ALL_KEYS as int, 0, m as int, th@),
            forall|x: int| 0 <= x < nth ==> #[trigger] ps@[x] as int == ksum(pkk, pvv, th@[x].key, 0, p as int),
            forall|v: i64| #[trigger] has_hit(th@, v) == (kcount(tkk, v, 0, m as int) > 0),
            merged_ok(kk, vv, thr as int, n as int, out@),
            forall|t: int| 0 <= t < out@.len() ==> !has_hit(th@, (#[trigger] out@[t]).key) || key_in(th@, e as int, out@[t].key),
            forall|i2: int| 0 <= i2 < nph && !has_hit(th@, #[trigger] ph@[i2].key) ==> has_hit(out@, ph@[i2].key),
            nph == ph@.len(),
            forall|e2: int| 0 <= e2 < e && ksum(kk, vv, #[trigger] th@[e2].key, 0, n as int) > thr ==> has_hit(out@, th@[e2].key),
        decreases nth - e,
    {
        let h = th[e];
        proof {
            lemma_segments(kk, vv, p as int, n as int, h.key);
            lemma_all_keys(pkk, pvv, h.key, p as int);
            lemma_all_keys(tkk, tvv, h.key, m as int);
            assert(th@[e as int] == h);
            assert(hits_sound(tkk, tvv, ALL_KEYS as int, 0, m as int, th@));
            assert(h.sum as int == ksum(tkk, tvv, h.key, 0, m as int));
            assert((p as int) * val_bound() + (m as int) * val_bound() == (n as int) * val_bound()) by (nonlinear_arith)
                requires p + m == n;
            assert((n as int) * val_bound() < 0x0100_0000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
                requires n <= 0xFFFF_FFFF_FFFF_FFFF;
        }
        let tot = h.sum + ps[e];
        if tot > thr {
            let ghost o0 = out@;
            let x = Hit { key: h.key, sum: tot };
            out.push(x);
            proof {
                assert(has_hit(th@, h.key)) by { assert(th@[e as int].key == h.key); }
                assert(out@[o0.len() as int] == x);
                assert forall|a: int, b: int| 0 <= a < b < out@.len() implies out@[a].key != out@[b].key by {
                    if b == o0.len() {
                        assert(out@[a] == o0[a]);
                        if key_in(th@, e as int, o0[a].key) {
                            let e2 = choose|e2: int| 0 <= e2 < e && #[trigger] th@[e2].key == o0[a].key;
                            assert(th@[e2].key < th@[e as int].key);
                        } else {
                            assert(!has_hit(th@, o0[a].key));
                        }
                    } else {
                        assert(out@[a] == o0[a] && out@[b] == o0[b]);
                    }
                }
                assert forall|t: int| 0 <= t < out@.len() implies
                    (#[trigger] out@[t]).sum as int == ksum(kk, vv, out@[t].key, 0, n as int) && out@[t].sum > thr
                        && kcount(kk, out@[t].key, 0, n as int) > 0 by {
                    if t < o0.len() { assert(out@[t] == o0[t]); }
                }
                assert forall|t: int| 0 <= t < out@.len() implies !has_hit(th@, (#[trigger] out@[t]).key) || key_in(th@, e + 1, out@[t].key) by {
                    if t < o0.len() {
                        assert(out@[t] == o0[t]);
                        if key_in(th@, e as int, o0[t].key) {
                            let e2 = choose|e2: int| 0 <= e2 < e && #[trigger] th@[e2].key == o0[t].key;
                            assert(th@[e2].key == out@[t].key);
                        }
                    } else {
                        assert(th@[e as int].key == out@[t].key);
                    }
                }
                assert forall|i2: int| 0 <= i2 < nph && !has_hit(th@, #[trigger] ph@[i2].key) implies has_hit(out@, ph@[i2].key) by {
                    let t = choose|t: int| 0 <= t < o0.len() && #[trigger] o0[t].key == ph@[i2].key;
                    assert(out@[t] == o0[t]);
                }
                assert forall|e2: int| 0 <= e2 < e + 1 && ksum(kk, vv, #[trigger] th@[e2].key, 0, n as int) > thr implies has_hit(out@, th@[e2].key) by {
                    if e2 < e {
                        let t = choose|t: int| 0 <= t < o0.len() && #[trigger] o0[t].key == th@[e2].key;
                        assert(out@[t] == o0[t]);
                    } else {
                        assert(out@[o0.len() as int].key == th@[e2].key);
                    }
                }
            }
        } else {
            proof {
                assert forall|t: int| 0 <= t < out@.len() implies !has_hit(th@, (#[trigger] out@[t]).key) || key_in(th@, e + 1, out@[t].key) by {
                    if key_in(th@, e as int, out@[t].key) {
                        let e2 = choose|e2: int| 0 <= e2 < e && #[trigger] th@[e2].key == out@[t].key;
                        assert(th@[e2].key == out@[t].key);
                    }
                }
            }
        }
        e = e + 1;
    }
    proof {
        // every key of the column over the threshold is in out
        assert forall|v: i64| kcount(kk, v, 0, n as int) > 0 && ksum(kk, vv, v, 0, n as int) > thr implies #[trigger] has_hit(out@, v) by {
            lemma_segments(kk, vv, p as int, n as int, v);
            lemma_all_keys(tkk, tvv, v, m as int);
            if has_hit(th@, v) {
                let e2 = choose|e2: int| 0 <= e2 < th@.len() && #[trigger] th@[e2].key == v;
                assert(ksum(kk, vv, th@[e2].key, 0, n as int) > thr);
            } else {
                assert(kcount(tkk, v, 0, m as int) == 0);
                assert(kcount(pkk, v, 0, p as int) > 0 && ksum(pkk, pvv, v, 0, p as int) > thr);
                assert(has_hit(ph@, v));
                let i2 = choose|i2: int| 0 <= i2 < ph@.len() && #[trigger] ph@[i2].key == v;
                assert(!has_hit(th@, ph@[i2].key));
            }
        }
    }
    Ok(RunsResult::Hits(out))
}

} // verus!
