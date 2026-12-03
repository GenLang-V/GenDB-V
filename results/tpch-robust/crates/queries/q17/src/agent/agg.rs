//! The per-bucket aggregation: one `AggTask` per slot bucket `b` (slots `s` with `s >> bsh == b`) reads the
//! bucket's hit records of every scan range and
//! 1. sums the quantity and counts the rows per slot, in arrays indexed by the slot's low bits (`loc`): every row
//!    of a slot's key is a hit of that slot, so these are the key's totals `ksum`/`kcnt` (`bucket_sums`);
//! 2. tests each hit against its slot's subquery value and sums the price and count of the qualifying hits
//!    (`bucket_total`): for a slot with `|sum| < 10^6` and fewer than `2 * 10^14` rows the test is
//!    `5 * q * cnt < sum` (`avgcmp::lemma_below_fast`); otherwise the slot's AVG `A` at scale `r` is computed once
//!    (`num_div_exec`, cached per slot) and the test is `5 * q * 10^(r - 2) < A` (`avgcmp::lemma_below_scaled`).
//!    A slot whose division leaves its executable domain is reported (`Err(slot)`: the capacity outcome).
//!
//! The bucket totals, summed over the buckets, are the totals over all hit rows (`lemma_bsum_total`): each hit row
//! is in exactly one bucket, the bucket of its key's slot.
//!
//! Both steps work on any range `t0..t1` of the bucket's lists (`brows_btw`). When one bucket holds more than
//! twice a worker's share of the records (a part with many lineitems is one slot, so one bucket), `split_pass`
//! cuts every bucket's lists into groups (`plan_chain`), computes the local totals per group (`SumTask`), adds
//! them per bucket (`add_lsums`), tests the hits per group against the bucket's totals (`TestTask`) and adds the
//! groups' results per bucket (`add_res`).
use vstd::prelude::*;
use vstd::pervasive::VecAdditionalExecFns;
use std::sync::Arc;
use crate::spec::fns::div::*;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::exec::value::EVal;
use crate::exec::fns::div::num_div_exec;
use crate::exec::numeric::{cmp_scaled, pow10_exec};
use crate::spec::numeric::pow10;
use crate::agent::tables::*;
use crate::agent::sub::*;
use crate::agent::joined::*;
use crate::agent::avgcmp::*;
use crate::agent::keys::*;
use crate::agent::scan::*;
use crate::agent::qualify::*;
use crate::agent::common::ranges::*;
use crate::agent::common::selection::*;
use crate::agent::common::keyset::contains_key;

verus! {

// ------------------------------------------------------------------------------------------------ slot indexes

/// The local index of slot `s` in its bucket: its low `bsh` bits.
pub open spec fn loc(s: usize, bsh: u64) -> u64 { (s as u64) & sub(1u64 << bsh, 1) }

/// The local index is below `2^bsh`.
proof fn lemma_loc_bound(s: usize, bsh: u64)
    requires bsh < 64,
    ensures loc(s, bsh) < (1u64 << bsh),
{
    let x = s as u64;
    assert(bsh < 64 ==> x & sub(1u64 << bsh, 1) < (1u64 << bsh)) by (bit_vector);
}

/// Two slots of one bucket with one local index are equal.
proof fn lemma_loc_inj(s: usize, t: usize, bsh: u64)
    requires bsh < 64, bkt(s, bsh) == bkt(t, bsh), loc(s, bsh) == loc(t, bsh),
    ensures s == t,
{
    let x = s as u64;
    let y = t as u64;
    assert((bsh < 64 && x >> bsh == y >> bsh && x & sub(1u64 << bsh, 1) == y & sub(1u64 << bsh, 1)) ==> x == y) by (bit_vector);
}

/// The listed rows of bucket `b`, over the whole lineitem table.
pub open spec fn brows(keys: Seq<i64>, bsh: u64, b: int, sv: StoresView) -> Seq<int> {
    range_filter(0, n_l(sv) as int, inbkt(keys, bsh, b, sv))
}

/// The rows of bucket `b` in scan range `t`.
pub open spec fn brows_at(keys: Seq<i64>, bsh: u64, b: int, sv: StoresView, bnd: Seq<usize>, t: int) -> Seq<int> {
    range_filter(bnd[t] as int, bnd[t + 1] as int, inbkt(keys, bsh, b, sv))
}

/// The rows of bucket `b` in the scan ranges `t0..t`.
pub open spec fn brows_btw(keys: Seq<i64>, bsh: u64, b: int, sv: StoresView, bnd: Seq<usize>, t0: int, t: int) -> Seq<int> {
    range_filter(bnd[t0] as int, bnd[t] as int, inbkt(keys, bsh, b, sv))
}

/// Every entry of the local totals of `m` rows is bounded by `m` rows' worth (quantities below `10^15`).
pub open spec fn lsums_bounded(ls: Seq<i128>, lc: Seq<i128>, m: int) -> bool {
    &&& ls.len() == lc.len()
    &&& forall|i: int| 0 <= i < ls.len() ==> -999_999_999_999_999 * m <= #[trigger] ls[i] <= 999_999_999_999_999 * m
            && 0 <= lc[i] <= m
}

/// The boundaries ascend.
proof fn lemma_bnd_mono(bnd: Seq<usize>, n: int, i: int, j: int)
    requires bnd_ok(bnd, n), 0 <= i <= j < bnd.len(),
    ensures bnd[i] <= bnd[j],
    decreases j - i,
{
    if i < j {
        lemma_bnd_mono(bnd, n, i, j - 1);
        assert(bnd[j - 1] <= bnd[j]);
    }
}

/// The rows of the ranges `t0..t`, then range `t`: the rows of the ranges `t0..t + 1`.
proof fn lemma_btw_step(keys: Seq<i64>, bsh: u64, b: int, sv: StoresView, bnd: Seq<usize>, t0: int, t: int)
    requires bnd_ok(bnd, n_l(sv) as int), 0 <= t0 <= t < bnd.len() - 1,
    ensures
        brows_btw(keys, bsh, b, sv, bnd, t0, t) + brows_at(keys, bsh, b, sv, bnd, t) == brows_btw(keys, bsh, b, sv, bnd, t0, t + 1),
        0 <= bnd[t0] <= bnd[t] <= bnd[t + 1] <= n_l(sv),
        brows_btw(keys, bsh, b, sv, bnd, t0, t0) == Seq::<int>::empty(),
{
    lemma_bnd_mono(bnd, n_l(sv) as int, t0, t);
    assert(bnd[t] <= bnd[t + 1]);
    lemma_range_filter_concat(bnd[t0] as int, bnd[t] as int, bnd[t + 1] as int, inbkt(keys, bsh, b, sv));
    assert(range_filter(bnd[t0] as int, bnd[t0] as int, inbkt(keys, bsh, b, sv)) =~= Seq::<int>::empty());
}

/// Adjacent groups of ranges concatenate; all ranges hold all rows of the bucket.
proof fn lemma_btw_concat(keys: Seq<i64>, bsh: u64, b: int, sv: StoresView, bnd: Seq<usize>, t0: int, t1: int, t2: int)
    requires bnd_ok(bnd, n_l(sv) as int), 0 <= t0 <= t1 <= t2 < bnd.len(),
    ensures
        brows_btw(keys, bsh, b, sv, bnd, t0, t1) + brows_btw(keys, bsh, b, sv, bnd, t1, t2) == brows_btw(keys, bsh, b, sv, bnd, t0, t2),
        brows_btw(keys, bsh, b, sv, bnd, 0, bnd.len() - 1) == brows(keys, bsh, b, sv),
        brows_btw(keys, bsh, b, sv, bnd, t0, t2).len() <= n_l(sv),
        forall|u: int| 0 <= u < brows_btw(keys, bsh, b, sv, bnd, t0, t2).len() ==>
            0 <= #[trigger] brows_btw(keys, bsh, b, sv, bnd, t0, t2)[u] < n_l(sv),
{
    lemma_bnd_mono(bnd, n_l(sv) as int, t0, t1);
    lemma_bnd_mono(bnd, n_l(sv) as int, t1, t2);
    lemma_range_filter_concat(bnd[t0] as int, bnd[t1] as int, bnd[t2] as int, inbkt(keys, bsh, b, sv));
    lemma_range_filter_members(bnd[t0] as int, bnd[t2] as int, inbkt(keys, bsh, b, sv));
}

/// Local totals over all rows of the bucket are the totals of its slots' keys.
proof fn lemma_lsums_total(ls: Seq<i128>, lc: Seq<i128>, keys: Seq<i64>, bsh: u64, b: int, sv: StoresView)
    requires lsums_ok(ls, lc, brows(keys, bsh, b, sv), keys, bsh, b, sv),
    ensures
        forall|s: int| 0 <= s < keys.len() && bkt(s as usize, bsh) == b ==>
            ls[loc(s as usize, bsh) as int] as int == ksum(sv, #[trigger] keys[s] as int)
            && lc[loc(s as usize, bsh) as int] as int == kcnt(sv, keys[s] as int),
{
    let nl = n_l(sv) as int;
    let p = inbkt(keys, bsh, b, sv);
    assert forall|s: int| 0 <= s < keys.len() && bkt(s as usize, bsh) == b implies
        ls[loc(s as usize, bsh) as int] as int == ksum(sv, #[trigger] keys[s] as int)
        && lc[loc(s as usize, bsh) as int] as int == kcnt(sv, keys[s] as int) by {
        let k = keys[s] as int;
        lemma_sum_range_filter(0, nl, p, kqty_term(sv, k));
        lemma_sum_range_filter(0, nl, p, kcnt_term(sv, k));
        assert forall|l: int| 0 <= l < nl implies #[trigger] guard(p, kqty_term(sv, k))(l) == kqty_term(sv, k)(l) by {
            if l_pkey(sv)[l] as int == k {
                assert(keys[s] == l_pkey(sv)[l]);
                assert(p(l));
            }
        }
        assert forall|l: int| 0 <= l < nl implies #[trigger] guard(p, kcnt_term(sv, k))(l) == kcnt_term(sv, k)(l) by {
            if l_pkey(sv)[l] as int == k {
                assert(keys[s] == l_pkey(sv)[l]);
                assert(p(l));
            }
        }
        lemma_range_sum_ext(0, nl, guard(p, kqty_term(sv, k)), kqty_term(sv, k));
        lemma_range_sum_ext(0, nl, guard(p, kcnt_term(sv, k)), kcnt_term(sv, k));
    }
}

/// The local totals: for every slot `s` of bucket `b`, entry `loc(s)` holds the quantity sum and the row count of
/// key `keys[s]` over the rows `xs`.
pub open spec fn lsums_ok(ls: Seq<i128>, lc: Seq<i128>, xs: Seq<int>, keys: Seq<i64>, bsh: u64, b: int, sv: StoresView) -> bool {
    forall|s: int| 0 <= s < keys.len() && bkt(s as usize, bsh) == b ==>
        ls[loc(s as usize, bsh) as int] as int == seq_sum(xs, kqty_term(sv, #[trigger] keys[s] as int))
        && lc[loc(s as usize, bsh) as int] as int == seq_sum(xs, kcnt_term(sv, keys[s] as int))
}

/// The record lists of bucket `b`, one per scan range: list `t` holds the bucket's rows of range `t`.
pub open spec fn col_ok(bv: Seq<Vec<Rec>>, bnd: Seq<usize>, b: int, keys: Seq<i64>, bsh: u64, sv: StoresView) -> bool {
    &&& bv.len() == bnd.len() - 1
    &&& forall|t: int| 0 <= t < bv.len() ==> bucket_ok(#[trigger] bv[t]@,
            range_filter(bnd[t] as int, bnd[t + 1] as int, inbkt(keys, bsh, b, sv)), keys, bsh, b, sv)
}

/// The common requirements of an aggregation step over bucket `b`.
pub open spec fn agg_pre(bv: Seq<Vec<Rec>>, nt: int, nb: int, b: int, keys: Seq<i64>, bsh: u64, sv: StoresView,
    bnd: Seq<usize>) -> bool {
    &&& 1 <= nt
    &&& nt == bnd.len() - 1
    &&& bnd_ok(bnd, n_l(sv) as int)
    &&& 0 <= b < nb
    &&& bsh < 31
    &&& col_ok(bv, bnd, b, keys, bsh, sv)
    &&& slots_ok(keys, nb, bsh)
    &&& domains_ok(sv)
    &&& sizes_ok(sv)
}

/// A sum over listed rows whose terms are bounded by `10^15 - 1` stays far inside `i128`.
proof fn lemma_rows_sum_bound(xs: Seq<int>, f: spec_fn(int) -> int, sv: StoresView)
    requires
        sizes_ok(sv), xs.len() < n_l(sv) + 1,
        forall|t: int| 0 <= t < xs.len() ==> -999_999_999_999_999 <= #[trigger] f(xs[t]) <= 999_999_999_999_999,
    ensures -sum_bound() < seq_sum(xs, f) < sum_bound(), sum_bound() < 0x8000_0000_0000_0000_0000_0000_0000_0000,
{
    lemma_seq_sum_bound(xs, f);
    lemma_sum_bound_small();
    let m = xs.len();
    assert(m <= n_l(sv));
    assert(n_l(sv) <= usize::MAX as int);
    assert(usize::MAX as int <= 0xffff_ffff_ffff_ffff);
    assert(999_999_999_999_999 * m < sum_bound()) by (nonlinear_arith) requires 0 <= m <= 0xffff_ffff_ffff_ffff;
}

/// The sum of a list of rows below `nl` whose terms are bounded by `coef_max()` (in absolute value).
pub proof fn lemma_seq_sum_bound(xs: Seq<int>, f: spec_fn(int) -> int)
    requires forall|t: int| 0 <= t < xs.len() ==> -999_999_999_999_999 <= #[trigger] f(xs[t]) <= 999_999_999_999_999,
    ensures -999_999_999_999_999 * xs.len() <= seq_sum(xs, f) <= 999_999_999_999_999 * xs.len(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let xi = xs.drop_last();
        assert forall|t: int| 0 <= t < xi.len() implies -999_999_999_999_999 <= #[trigger] f(xi[t]) <= 999_999_999_999_999 by {
            assert(xi[t] == xs[t]);
        }
        lemma_seq_sum_bound(xi, f);
        assert(f(xs.last()) == f(xs[xs.len() - 1]));
    }
}

// ------------------------------------------------------------------------------------------------ step 1: sums

/// One record more: only its slot's local totals grow.
proof fn lemma_lsums_step(ls: Seq<i128>, lc: Seq<i128>, xs: Seq<int>, keys: Seq<i64>, bsh: u64, b: int, nb: int,
    sv: StoresView, l: int, s0: usize, ls2: Seq<i128>, lc2: Seq<i128>)
    requires
        lsums_ok(ls, lc, xs, keys, bsh, b, sv), slots_ok(keys, nb, bsh),
        s0 < keys.len(), keys[s0 as int] == l_pkey(sv)[l], bkt(s0, bsh) == b,
        ls.len() == (1u64 << bsh) as int, ls.len() == lc.len(),
        ls2 == ls.update(loc(s0, bsh) as int, (ls[loc(s0, bsh) as int] + l_qty(sv)[l]) as i128),
        lc2 == lc.update(loc(s0, bsh) as int, (lc[loc(s0, bsh) as int] + 1) as i128),
        ls[loc(s0, bsh) as int] + l_qty(sv)[l] == (ls[loc(s0, bsh) as int] + l_qty(sv)[l]) as i128,
        lc[loc(s0, bsh) as int] + 1 == (lc[loc(s0, bsh) as int] + 1) as i128,
    ensures lsums_ok(ls2, lc2, xs.push(l), keys, bsh, b, sv),
{
    assert forall|s: int| 0 <= s < keys.len() && bkt(s as usize, bsh) == b implies
        ls2[loc(s as usize, bsh) as int] as int == seq_sum(xs.push(l), kqty_term(sv, #[trigger] keys[s] as int))
        && lc2[loc(s as usize, bsh) as int] as int == seq_sum(xs.push(l), kcnt_term(sv, keys[s] as int)) by {
        lemma_seq_sum_push(xs, l, kqty_term(sv, keys[s] as int));
        lemma_seq_sum_push(xs, l, kcnt_term(sv, keys[s] as int));
        lemma_loc_bound(s as usize, bsh);
        lemma_loc_bound(s0, bsh);
        if s != s0 as int {
            assert(keys[s] != keys[s0 as int]);
            if loc(s as usize, bsh) == loc(s0, bsh) {
                lemma_loc_inj(s as usize, s0, bsh);
            }
        }
    }
}

/// The local totals of bucket `b` (arrays of `2^bsh` entries): for each slot `s` of the bucket, entry `loc(s)` is
/// `ksum`/`kcnt` of its key.
fn bucket_sums(bv: &Vec<Vec<Rec>>, nt: usize, nb: usize, b: usize, bsh: u64, t0: usize, t1: usize, Ghost(bnd): Ghost<Seq<usize>>,
    Ghost(keys): Ghost<Seq<i64>>, Ghost(sv): Ghost<StoresView>) -> (r: (Vec<i128>, Vec<i128>))
    requires agg_pre(bv@, nt as int, nb as int, b as int, keys, bsh, sv, bnd), t0 < t1 <= nt,
    ensures
        r.0@.len() == (1u64 << bsh) as int, r.1@.len() == (1u64 << bsh) as int,
        lsums_ok(r.0@, r.1@, brows_btw(keys, bsh, b as int, sv, bnd, t0 as int, t1 as int), keys, bsh, b as int, sv),
        lsums_bounded(r.0@, r.1@, brows_btw(keys, bsh, b as int, sv, bnd, t0 as int, t1 as int).len() as int),
{
    let ghost nl = n_l(sv) as int;
    let span: usize = 1usize << bsh;
    proof {
        assert(bsh < 31 ==> (1u64 << bsh) <= 0x8000_0000u64) by (bit_vector);
        assert((1usize << bsh) as int == (1u64 << bsh) as int) by (bit_vector) requires bsh < 31;
    }
    let mut ls: Vec<i128> = vec![0i128; span];
    let mut lc: Vec<i128> = vec![0i128; span];
    proof {
        assert forall|i: int| 0 <= i < span implies ls@[i] == 0 && lc@[i] == 0 by {
            assert(vstd::pervasive::cloned(0i128, ls@[i]));
            assert(vstd::pervasive::cloned(0i128, lc@[i]));
        }
        lemma_btw_step(keys, bsh, b as int, sv, bnd, t0 as int, t0 as int);
        assert forall|s: int| 0 <= s < keys.len() && bkt(s as usize, bsh) == b implies
            ls@[loc(s as usize, bsh) as int] as int == seq_sum(Seq::<int>::empty(), kqty_term(sv, #[trigger] keys[s] as int))
            && lc@[loc(s as usize, bsh) as int] as int == seq_sum(Seq::<int>::empty(), kcnt_term(sv, keys[s] as int)) by {
            lemma_loc_bound(s as usize, bsh);
        }
    }
    let mut t: usize = t0;
    while t < t1
        invariant
            agg_pre(bv@, nt as int, nb as int, b as int, keys, bsh, sv, bnd), nl == n_l(sv), t0 <= t <= t1, t1 <= nt,
            span as int == (1u64 << bsh) as int, ls@.len() == span, lc@.len() == span,
            lsums_ok(ls@, lc@, brows_btw(keys, bsh, b as int, sv, bnd, t0 as int, t as int), keys, bsh, b as int, sv),
            lsums_bounded(ls@, lc@, brows_btw(keys, bsh, b as int, sv, bnd, t0 as int, t as int).len() as int),
        decreases t1 - t,
    {
        let ghost x0 = brows_btw(keys, bsh, b as int, sv, bnd, t0 as int, t as int);
        let ghost rt = brows_at(keys, bsh, b as int, sv, bnd, t as int);
        proof {
            lemma_btw_step(keys, bsh, b as int, sv, bnd, t0 as int, t as int);
            lemma_range_filter_members(bnd[t0 as int] as int, bnd[t + 1] as int, inbkt(keys, bsh, b as int, sv));
            assert(bucket_ok(bv@[t as int]@, rt, keys, bsh, b as int, sv));
        }
        let v = &bv[t];
        assert(bucket_ok(v@, rt, keys, bsh, b as int, sv));
        let used = v.len();
        let mut j: usize = 0;
        while j < used
            invariant
                agg_pre(bv@, nt as int, nb as int, b as int, keys, bsh, sv, bnd), nl == n_l(sv),
                span as int == (1u64 << bsh) as int, ls@.len() == span, lc@.len() == span,
                used == v@.len(), j <= used, bucket_ok(v@, rt, keys, bsh, b as int, sv),
                (x0 + rt).len() <= nl,
                forall|u: int| 0 <= u < (x0 + rt).len() ==> 0 <= #[trigger] (x0 + rt)[u] < nl,
                lsums_ok(ls@, lc@, x0 + rt.take(j as int), keys, bsh, b as int, sv),
                lsums_bounded(ls@, lc@, (x0 + rt.take(j as int)).len() as int),
            decreases used - j,
        {
            let ghost xs = x0 + rt.take(j as int);
            let (s0, q, _pr) = v[j];
            let ghost l = rt[j as int];
            let i = loc_of(s0, bsh);
            proof {
                assert(rec_ok(v@[j as int], l, keys, sv) && bkt(v@[j as int].0, bsh) == b);
                assert((x0 + rt)[x0.len() + j] == l);
                // the slot's totals so far are bounded by the rows so far
                let fq = kqty_term(sv, keys[s0 as int] as int);
                let fc = kcnt_term(sv, keys[s0 as int] as int);
                assert forall|u: int| 0 <= u < xs.len() implies -999_999_999_999_999 <= #[trigger] fq(xs[u]) <= 999_999_999_999_999 by {
                    assert(xs[u] == (x0 + rt)[u]);
                    assert(num15(l_qty(sv)[xs[u]]));
                }
                assert forall|u: int| 0 <= u < xs.len() implies -999_999_999_999_999 <= #[trigger] fc(xs[u]) <= 999_999_999_999_999 by {}
                lemma_rows_sum_bound(xs, fq, sv);
                lemma_rows_sum_bound(xs, fc, sv);
                assert(num15(l_qty(sv)[l]));
                assert(ls@[i as int] as int == seq_sum(xs, fq));
            }
            let ghost ls0 = ls@;
            let ghost lc0 = lc@;
            let a = ls[i];
            let c = lc[i];
            ls.set(i, a + q as i128);
            lc.set(i, c + 1);
            proof {
                lemma_lsums_step(ls0, lc0, xs, keys, bsh, b as int, nb as int, sv, l, s0, ls@, lc@);
                lemma_take_step(rt, j as int);
                assert(x0 + rt.take(j + 1) =~= xs.push(l));
                let m = xs.len() as int;
                assert forall|u: int| 0 <= u < ls@.len() implies -999_999_999_999_999 * (m + 1) <= #[trigger] ls@[u]
                    <= 999_999_999_999_999 * (m + 1) && 0 <= lc@[u] <= m + 1 by {
                    if u != i as int {
                        assert(ls@[u] == ls0[u] && lc@[u] == lc0[u]);
                    }
                }
            }
            j = j + 1;
        }
        proof { assert(rt.take(used as int) =~= rt); }
        t = t + 1;
    }
    (ls, lc)
}

// ------------------------------------------------------------------------------------------------ step 2: totals

/// The local totals of bucket `b` are the totals of its slots' keys.
pub open spec fn ltot_ok(ls: Seq<i128>, lc: Seq<i128>, keys: Seq<i64>, bsh: u64, b: int, sv: StoresView) -> bool {
    &&& ls.len() == (1u64 << bsh) as int && lc.len() == (1u64 << bsh) as int
    &&& forall|s: int| 0 <= s < keys.len() && bkt(s as usize, bsh) == b ==>
            ls[loc(s as usize, bsh) as int] as int == ksum(sv, #[trigger] keys[s] as int)
            && lc[loc(s as usize, bsh) as int] as int == kcnt(sv, keys[s] as int)
}

/// The cached AVGs: for every slot `s` of bucket `b` whose entry is `known`, the coefficient and scale of its
/// key's AVG.
pub open spec fn avgs_ok(known: Seq<bool>, coef: Seq<i128>, scale: Seq<u32>, fastp: Seq<bool>, keys: Seq<i64>, bsh: u64, b: int,
    sv: StoresView) -> bool {
    forall|s: int| 0 <= s < keys.len() && bkt(s as usize, bsh) == b && known[loc(s as usize, bsh) as int] ==>
        coef[loc(s as usize, bsh) as int] as int == avg_coeff(sv, #[trigger] keys[s] as int)
        && scale[loc(s as usize, bsh) as int] as nat == avg_scale(sv, keys[s] as int)
        && (fastp[loc(s as usize, bsh) as int] ==> 2 * pow10((avg_scale(sv, keys[s] as int) - 2) as nat) > kcnt(sv, keys[s] as int))
}

/// The result of the rows `xs` of one bucket: the totals of its qualifying rows, or a slot whose AVG leaves its
/// executable domain.
pub open spec fn part_res_ok(r: Result<(i128, i128), usize>, xs: Seq<int>, keys: Seq<i64>, sv: StoresView) -> bool {
    match r {
        Ok(x) => x.0 as int == seq_sum(xs, fprice(sv)) && x.1 as int == seq_sum(xs, fcnt(sv)),
        Err(s) => s < keys.len() && kcnt(sv, keys[s as int] as int) > 0
            && !num_div_fits(ksum(sv, keys[s as int] as int), 2, kcnt(sv, keys[s as int] as int), 0),
    }
}

/// The result of one bucket: the result of all its rows.
pub open spec fn bucket_res_ok(r: Result<(i128, i128), usize>, keys: Seq<i64>, bsh: u64, b: int, sv: StoresView) -> bool {
    part_res_ok(r, brows(keys, bsh, b, sv), keys, sv)
}

/// The local index of slot `s`.
#[inline(always)]
fn loc_of(s: usize, bsh: u64) -> (i: usize)
    requires bsh < 31,
    ensures i as int == loc(s, bsh) as int, (i as int) < (1u64 << bsh) as int,
    no_unwind
{
    proof {
        assert(bsh < 64 ==> (1u64 << bsh) >= 1u64) by (bit_vector);
        lemma_loc_bound(s, bsh);
        assert(bsh < 31 ==> (1u64 << bsh) <= 0x8000_0000u64) by (bit_vector);
    }
    let x = (s as u64) & ((1u64 << bsh) - 1);
    assert(x == loc(s, bsh));
    x as usize
}

/// The test of one hit (slot `s`, quantity `q` of row `l`): `q < 0.2 * AVG` of its key, with the slot's totals
/// `m`/`c`; the slot's AVG is computed into the cache on first use.
fn hit_below(s: usize, q: i64, m: i128, c: i128, known: &mut Vec<bool>, coef: &mut Vec<i128>, scale: &mut Vec<u32>,
    fastp: &mut Vec<bool>,
    bsh: u64, Ghost(l): Ghost<int>, Ghost(keys): Ghost<Seq<i64>>, Ghost(b): Ghost<int>, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<bool, usize>)
    requires
        domains_ok(sv), sizes_ok(sv), bsh < 31, 0 <= l < n_l(sv), keys.len() <= usize::MAX,
        s < keys.len(), keys[s as int] == l_pkey(sv)[l], bkt(s, bsh) == b, q as int == l_qty(sv)[l] as int,
        m as int == ksum(sv, keys[s as int] as int), c as int == kcnt(sv, keys[s as int] as int),
        old(known)@.len() == (1u64 << bsh) as int, old(coef)@.len() == (1u64 << bsh) as int,
        old(scale)@.len() == (1u64 << bsh) as int, old(fastp)@.len() == (1u64 << bsh) as int,
        avgs_ok(old(known)@, old(coef)@, old(scale)@, old(fastp)@, keys, bsh, b, sv),
    ensures
        final(known)@.len() == old(known)@.len(), final(coef)@.len() == old(coef)@.len(),
        final(scale)@.len() == old(scale)@.len(), final(fastp)@.len() == old(fastp)@.len(),
        avgs_ok(final(known)@, final(coef)@, final(scale)@, final(fastp)@, keys, bsh, b, sv),
        r matches Ok(x) ==> x == below(sv, l_qty(sv)[l] as int, l_pkey(sv)[l] as int),
        r matches Err(e) ==> e == s,
        r is Err ==> kcnt(sv, keys[s as int] as int) > 0
            && !num_div_fits(ksum(sv, keys[s as int] as int), 2, kcnt(sv, keys[s as int] as int), 0),
{
    let ghost k = keys[s as int] as int;
    proof {
        lemma_kcnt_pos(sv, l);
        lemma_ktotals_bounds(sv, k);
        lemma_below_avg(sv, q as int, k);
        assert(num15(l_qty(sv)[l]));
    }
    assert(0 < c <= 0xFFFF_FFFF_FFFF_FFFFi128) by {
        assert(n_l(sv) <= usize::MAX as int);
        assert(usize::MAX as int <= 0xffff_ffff_ffff_ffff);
    }
    let q5 = 5 * (q as i128);
    assert(-5_000_000_000_000_000 < q5 < 5_000_000_000_000_000);
    assert(-100_000_000_000_000_000_000_000_000_000_000_000 < q5 * c < 100_000_000_000_000_000_000_000_000_000_000_000) by (nonlinear_arith)
        requires -5_000_000_000_000_000 < q5 < 5_000_000_000_000_000, 0 < c <= 0xFFFF_FFFF_FFFF_FFFFi128;
    assert(q5 * c == 5 * (q as int) * (c as int)) by (nonlinear_arith) requires q5 == 5 * (q as int);
    if c < 200_000_000_000_000 && -1_000_000 < m && m < 1_000_000 {
        proof { lemma_below_fast(q as int, m as int, c as int); }
        return Ok(q5 * c < m);
    }
    let i = loc_of(s, bsh);
    if !known[i] {
        proof { lemma_avg_in_range(sv, k); }
        match num_div_exec(m, 2, c, 0) {
            Ok(Ok(EVal::Num { coeff, scale: sc })) => {
                // the fast form holds when 2 * 10^(sc - 2) > c
                let fast = match pow10_exec(sc - 2) {
                    Some(p) => {
                        proof { crate::spec::numeric::lemma_pow10_positive((sc - 2) as nat); }
                        p >= c || 2 * p > c
                    },
                    None => {
                        proof { crate::spec::numeric::lemma_pow10_positive((sc - 2) as nat); }
                        true
                    },
                };
                let ghost kn0 = known@;
                known.set(i, true);
                coef.set(i, coeff);
                scale.set(i, sc);
                fastp.set(i, fast);
                proof {
                    assert(fast ==> 2 * pow10((avg_scale(sv, k) - 2) as nat) > kcnt(sv, k));
                    assert forall|t: int| 0 <= t < keys.len() && bkt(t as usize, bsh) == b && known@[loc(t as usize, bsh) as int] implies
                        coef@[loc(t as usize, bsh) as int] as int == avg_coeff(sv, #[trigger] keys[t] as int)
                        && scale@[loc(t as usize, bsh) as int] as nat == avg_scale(sv, keys[t] as int)
                        && (fastp@[loc(t as usize, bsh) as int] ==> 2 * pow10((avg_scale(sv, keys[t] as int) - 2) as nat) > kcnt(sv, keys[t] as int)) by {
                        if loc(t as usize, bsh) == loc(s, bsh) {
                            lemma_loc_inj(t as usize, s, bsh);
                        } else {
                            assert(kn0[loc(t as usize, bsh) as int]);
                        }
                    }
                }
            },
            Ok(_) => {
                proof { assert(false); }
                return Err(s);
            },
            Err(_) => {
                return Err(s);
            },
        }
    }
    proof { assert(known@[loc(s, bsh) as int]); }
    if fastp[i] {
        proof { lemma_below_fast_p(q as int, m as int, c as int); }
        return Ok(q5 * c < m);
    }
    proof { lemma_below_scaled(q as int, m as int, c as int); }
    let a = coef[i];
    let r = scale[i];
    let cmp = cmp_scaled(q5, r - 2, a);
    Ok(cmp < 0)
}

/// One hit record (row `l`, after the rows `xs`) added to the totals of the qualifying rows.
#[inline(always)]
fn tally_hit(r: Rec, ls: &Vec<i128>, lc: &Vec<i128>, known: &mut Vec<bool>, coef: &mut Vec<i128>, scale: &mut Vec<u32>,
    fastp: &mut Vec<bool>,
    tot: &mut i128, cnt: &mut i128, bsh: u64,
    Ghost(xs): Ghost<Seq<int>>, Ghost(l): Ghost<int>, Ghost(keys): Ghost<Seq<i64>>, Ghost(b): Ghost<int>, Ghost(sv): Ghost<StoresView>)
    -> (res: Result<(), usize>)
    requires
        domains_ok(sv), sizes_ok(sv), bsh < 31, keys.len() <= usize::MAX,
        rec_ok(r, l, keys, sv), bkt(r.0, bsh) == b,
        ltot_ok(ls@, lc@, keys, bsh, b, sv),
        old(known)@.len() == (1u64 << bsh) as int, old(coef)@.len() == (1u64 << bsh) as int,
        old(scale)@.len() == (1u64 << bsh) as int, old(fastp)@.len() == (1u64 << bsh) as int,
        avgs_ok(old(known)@, old(coef)@, old(scale)@, old(fastp)@, keys, bsh, b, sv),
        xs.len() < n_l(sv), forall|u: int| 0 <= u < xs.len() ==> 0 <= #[trigger] xs[u] < n_l(sv),
        *old(tot) as int == seq_sum(xs, fprice(sv)), *old(cnt) as int == seq_sum(xs, fcnt(sv)),
    ensures
        final(known)@.len() == old(known)@.len(), final(coef)@.len() == old(coef)@.len(),
        final(scale)@.len() == old(scale)@.len(), final(fastp)@.len() == old(fastp)@.len(),
        avgs_ok(final(known)@, final(coef)@, final(scale)@, final(fastp)@, keys, bsh, b, sv),
        res is Ok ==> *final(tot) as int == seq_sum(xs.push(l), fprice(sv)) && *final(cnt) as int == seq_sum(xs.push(l), fcnt(sv)),
        res matches Err(e) ==> e < keys.len() && kcnt(sv, keys[e as int] as int) > 0
            && !num_div_fits(ksum(sv, keys[e as int] as int), 2, kcnt(sv, keys[e as int] as int), 0),
{
    let (s0, q, pr) = r;
    let i = loc_of(s0, bsh);
    proof {
        assert(ls@[i as int] as int == ksum(sv, keys[s0 as int] as int));
        assert forall|u: int| 0 <= u < xs.len() implies -999_999_999_999_999 <= #[trigger] (fprice(sv))(xs[u]) <= 999_999_999_999_999 by {
            assert(num15(l_qty(sv)[xs[u]]) && num15(l_price(sv)[xs[u]]));
        }
        assert forall|u: int| 0 <= u < xs.len() implies -999_999_999_999_999 <= #[trigger] (fcnt(sv))(xs[u]) <= 999_999_999_999_999 by {}
        lemma_rows_sum_bound(xs, fprice(sv), sv);
        lemma_rows_sum_bound(xs, fcnt(sv), sv);
        assert(num15(l_qty(sv)[l]) && num15(l_price(sv)[l]));
        lemma_seq_sum_push(xs, l, fprice(sv));
        lemma_seq_sum_push(xs, l, fcnt(sv));
    }
    let m = ls[i];
    let c = lc[i];
    match hit_below(s0, q, m, c, known, coef, scale, fastp, bsh, Ghost(l), Ghost(keys), Ghost(b), Ghost(sv)) {
        Ok(yes) => {
            if yes {
                *tot = *tot + pr as i128;
                *cnt = *cnt + 1;
            }
            Ok(())
        },
        Err(e) => Err(e),
    }
}

/// The totals of the qualifying rows of bucket `b`, from its local totals.
fn bucket_total(bv: &Vec<Vec<Rec>>, nt: usize, nb: usize, b: usize, bsh: u64, t0: usize, t1: usize, Ghost(bnd): Ghost<Seq<usize>>,
    ls: &Vec<i128>, lc: &Vec<i128>, Ghost(keys): Ghost<Seq<i64>>, Ghost(sv): Ghost<StoresView>) -> (r: Result<(i128, i128), usize>)
    requires
        agg_pre(bv@, nt as int, nb as int, b as int, keys, bsh, sv, bnd), t0 < t1 <= nt,
        ls@.len() == (1u64 << bsh) as int, lc@.len() == (1u64 << bsh) as int,
        forall|s: int| 0 <= s < keys.len() && bkt(s as usize, bsh) == b ==>
            ls@[loc(s as usize, bsh) as int] as int == ksum(sv, #[trigger] keys[s] as int)
            && lc@[loc(s as usize, bsh) as int] as int == kcnt(sv, keys[s] as int),
    ensures part_res_ok(r, brows_btw(keys, bsh, b as int, sv, bnd, t0 as int, t1 as int), keys, sv),
{
    proof { assert(ltot_ok(ls@, lc@, keys, bsh, b as int, sv)); }
    let ghost nl = n_l(sv) as int;
    let span: usize = 1usize << bsh;
    proof {
        assert(bsh < 31 ==> (1u64 << bsh) <= 0x8000_0000u64) by (bit_vector);
        assert((1usize << bsh) as int == (1u64 << bsh) as int) by (bit_vector) requires bsh < 31;
    }
    let mut known: Vec<bool> = vec![false; span];
    let mut coef: Vec<i128> = vec![0i128; span];
    let mut scale: Vec<u32> = vec![0u32; span];
    let mut fastp: Vec<bool> = vec![false; span];
    proof {
        assert forall|i: int| 0 <= i < span implies !known@[i] by {
            assert(vstd::pervasive::cloned(false, known@[i]));
        }
        assert forall|s: int| 0 <= s < keys.len() && bkt(s as usize, bsh) == b implies !known@[#[trigger] loc(s as usize, bsh) as int] by {
            lemma_loc_bound(s as usize, bsh);
        }
        lemma_btw_step(keys, bsh, b as int, sv, bnd, t0 as int, t0 as int);
    }
    let mut tot: i128 = 0;
    let mut cnt: i128 = 0;
    let mut t: usize = t0;
    while t < t1
        invariant
            agg_pre(bv@, nt as int, nb as int, b as int, keys, bsh, sv, bnd), nl == n_l(sv), t0 <= t <= t1, t1 <= nt,
            ltot_ok(ls@, lc@, keys, bsh, b as int, sv),
            known@.len() == (1u64 << bsh) as int, coef@.len() == (1u64 << bsh) as int, scale@.len() == (1u64 << bsh) as int,
            fastp@.len() == (1u64 << bsh) as int,
            avgs_ok(known@, coef@, scale@, fastp@, keys, bsh, b as int, sv),
            tot as int == seq_sum(brows_btw(keys, bsh, b as int, sv, bnd, t0 as int, t as int), fprice(sv)),
            cnt as int == seq_sum(brows_btw(keys, bsh, b as int, sv, bnd, t0 as int, t as int), fcnt(sv)),
        decreases t1 - t,
    {
        let ghost x0 = brows_btw(keys, bsh, b as int, sv, bnd, t0 as int, t as int);
        let ghost rt = brows_at(keys, bsh, b as int, sv, bnd, t as int);
        proof {
            lemma_btw_step(keys, bsh, b as int, sv, bnd, t0 as int, t as int);
            lemma_range_filter_members(bnd[t0 as int] as int, bnd[t + 1] as int, inbkt(keys, bsh, b as int, sv));
            assert(bucket_ok(bv@[t as int]@, rt, keys, bsh, b as int, sv));
        }
        let v = &bv[t];
        assert(bucket_ok(v@, rt, keys, bsh, b as int, sv));
        let used = v.len();
        let mut j: usize = 0;
        while j < used
            invariant
                agg_pre(bv@, nt as int, nb as int, b as int, keys, bsh, sv, bnd), nl == n_l(sv),
                ltot_ok(ls@, lc@, keys, bsh, b as int, sv),
                known@.len() == (1u64 << bsh) as int, coef@.len() == (1u64 << bsh) as int, scale@.len() == (1u64 << bsh) as int,
                fastp@.len() == (1u64 << bsh) as int,
            fastp@.len() == (1u64 << bsh) as int,
                avgs_ok(known@, coef@, scale@, fastp@, keys, bsh, b as int, sv),
                used == v@.len(), j <= used, bucket_ok(v@, rt, keys, bsh, b as int, sv),
                (x0 + rt).len() <= nl, keys.len() <= usize::MAX,
                forall|u: int| 0 <= u < (x0 + rt).len() ==> 0 <= #[trigger] (x0 + rt)[u] < nl,
                tot as int == seq_sum(x0 + rt.take(j as int), fprice(sv)),
                cnt as int == seq_sum(x0 + rt.take(j as int), fcnt(sv)),
            decreases used - j,
        {
            let ghost xs = x0 + rt.take(j as int);
            let ghost l = rt[j as int];
            proof {
                assert(rec_ok(v@[j as int], l, keys, sv) && bkt(v@[j as int].0, bsh) == b);
                assert((x0 + rt)[x0.len() + j] == l);
                lemma_take_step(rt, j as int);
                assert(x0 + rt.take(j + 1) =~= xs.push(l));
                assert forall|u: int| 0 <= u < xs.len() implies 0 <= #[trigger] xs[u] < nl by {
                    assert(xs[u] == (x0 + rt)[u]);
                }
            }
            match tally_hit(v[j], ls, lc, &mut known, &mut coef, &mut scale, &mut fastp, &mut tot, &mut cnt, bsh,
                Ghost(xs), Ghost(l), Ghost(keys), Ghost(b as int), Ghost(sv)) {
                Ok(()) => {},
                Err(e) => { return Err(e); },
            }
            j = j + 1;
        }
        proof { assert(rt.take(used as int) =~= rt); }
        t = t + 1;
    }
    Ok((tot, cnt))
}

/// One task: bucket `b` of the scan's records.
pub struct AggTask {
    /// The bucket's record lists, one per scan range (owned: freed by the task).
    pub col: Vec<Vec<Rec>>,
    pub nt: usize,
    pub nb: usize,
    pub b: usize,
    pub bsh: u64,
    pub keys: Ghost<Seq<i64>>,
    pub sv: Ghost<StoresView>,
    pub bnd: Ghost<Seq<usize>>,
}

impl WorkerTask for AggTask {
    type Output = Result<(i128, i128), usize>;

    open spec fn pre(&self) -> bool {
        agg_pre(self.col@, self.nt as int, self.nb as int, self.b as int, self.keys@, self.bsh, self.sv@, self.bnd@)
    }

    open spec fn post(&self, out: Result<(i128, i128), usize>) -> bool {
        bucket_res_ok(out, self.keys@, self.bsh, self.b as int, self.sv@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        let b = self.b as u64;
        (b, if b < 0xFFFF_FFFF_FFFF_FFFFu64 { b + 1 } else { b })
    }

    fn run(self) -> (out: Result<(i128, i128), usize>) {
        let (ls, lc) = bucket_sums(&self.col, self.nt, self.nb, self.b, self.bsh, 0, self.nt, self.bnd, self.keys, self.sv);
        proof {
            lemma_btw_concat(self.keys@, self.bsh, self.b as int, self.sv@, self.bnd@, 0, 0, self.nt as int);
            lemma_lsums_total(ls@, lc@, self.keys@, self.bsh, self.b as int, self.sv@);
        }
        bucket_total(&self.col, self.nt, self.nb, self.b, self.bsh, 0, self.nt, self.bnd, &ls, &lc, self.keys, self.sv)
    }
}

/// The scan's record lists regrouped by bucket: `cols[b][t]` is task `t`'s list of bucket `b` (the lists are moved,
/// not copied), so that each aggregation task owns, and frees, its bucket's lists.
fn by_bucket(outs: Vec<Vec<Vec<Rec>>>, nb: usize, Ghost(bnd): Ghost<Seq<usize>>, Ghost(keys): Ghost<Seq<i64>>,
    Ghost(bsh): Ghost<u64>, Ghost(sv): Ghost<StoresView>) -> (cols: Vec<Vec<Vec<Rec>>>)
    requires scan_ok(outs@, bnd, nb as int, keys, bsh, sv),
    ensures cols@.len() == nb, forall|b: int| 0 <= b < nb ==> col_ok(#[trigger] cols@[b]@, bnd, b, keys, bsh, sv),
{
    let ghost o0 = outs@;
    let nt = outs.len();
    let mut outs = outs;
    let mut cols: Vec<Vec<Vec<Rec>>> = Vec::new();
    let mut b: usize = 0;
    while b < nb
        invariant b <= nb, cols@.len() == b, forall|c: int| 0 <= c < b ==> (#[trigger] cols@[c])@.len() == 0,
        decreases nb - b,
    {
        cols.push(Vec::new());
        b = b + 1;
    }
    let mut t: usize = 0;
    while t < nt
        invariant
            scan_ok(o0, bnd, nb as int, keys, bsh, sv), nt == o0.len(), outs@.len() == nt, t <= nt,
            forall|u: int| t <= u < nt ==> #[trigger] outs@[u] == o0[u],
            cols@.len() == nb,
            forall|c: int| 0 <= c < nb ==> (#[trigger] cols@[c])@.len() == t,
            forall|c: int, u: int| 0 <= c < nb && 0 <= u < t ==> (#[trigger] cols@[c])@[u] == (#[trigger] o0[u])@[c],
        decreases nt - t,
    {
        let mut w: Vec<Vec<Rec>> = Vec::new();
        outs.set_and_swap(t, &mut w);
        assert(w == o0[t as int]);
        assert(buckets_ok(o0[t as int]@, nb as int, bnd[t as int] as int, bnd[t + 1] as int, keys, bsh, sv));
        let mut c: usize = 0;
        while c < nb
            invariant
                nt == o0.len(), t < nt, w@.len() == nb, c <= nb, cols@.len() == nb,
                forall|d: int| c <= d < nb ==> #[trigger] w@[d] == o0[t as int]@[d],
                forall|d: int| 0 <= d < c ==> (#[trigger] cols@[d])@.len() == t + 1,
                forall|d: int| c <= d < nb ==> (#[trigger] cols@[d])@.len() == t,
                forall|d: int, u: int| 0 <= d < nb && 0 <= u < t ==> (#[trigger] cols@[d])@[u] == (#[trigger] o0[u])@[d],
                forall|d: int| 0 <= d < c ==> (#[trigger] cols@[d])@[t as int] == o0[t as int]@[d],
            decreases nb - c,
        {
            let mut x: Vec<Rec> = Vec::new();
            w.set_and_swap(c, &mut x);
            let mut col: Vec<Vec<Rec>> = Vec::new();
            let ghost cols0 = cols@;
            cols.set_and_swap(c, &mut col);
            col.push(x);
            cols.set_and_swap(c, &mut col);
            proof {
                assert forall|d: int| 0 <= d < nb && d != c implies #[trigger] cols@[d] == cols0[d] by {}
            }
            c = c + 1;
        }
        t = t + 1;
    }
    proof {
        assert forall|b: int| 0 <= b < nb implies col_ok(#[trigger] cols@[b]@, bnd, b, keys, bsh, sv) by {
            assert forall|u: int| 0 <= u < cols@[b]@.len() implies bucket_ok(#[trigger] cols@[b]@[u]@,
                range_filter(bnd[u] as int, bnd[u + 1] as int, inbkt(keys, bsh, b, sv)), keys, bsh, b, sv) by {
                assert(cols@[b]@[u] == o0[u]@[b]);
                assert(buckets_ok(o0[u]@, nb as int, bnd[u] as int, bnd[u + 1] as int, keys, bsh, sv));
            }
        }
    }
    cols
}

// ------------------------------------------------------------------------------------------------ split buckets

/// Records per group of lists at least, when buckets are split.
pub const MIN_GROUP_RECS: usize = 32768;

/// One task of the split pass, step 1: the local totals of the lists `t0..t1` of bucket `b`.
pub struct SumTask {
    pub col: Arc<Vec<Vec<Rec>>>,
    pub nt: usize,
    pub nb: usize,
    pub b: usize,
    pub bsh: u64,
    pub t0: usize,
    pub t1: usize,
    pub keys: Ghost<Seq<i64>>,
    pub sv: Ghost<StoresView>,
    pub bnd: Ghost<Seq<usize>>,
}

impl WorkerTask for SumTask {
    type Output = (Vec<i128>, Vec<i128>);

    open spec fn pre(&self) -> bool {
        &&& agg_pre(self.col@, self.nt as int, self.nb as int, self.b as int, self.keys@, self.bsh, self.sv@, self.bnd@)
        &&& self.t0 < self.t1 <= self.nt
    }

    open spec fn post(&self, out: (Vec<i128>, Vec<i128>)) -> bool {
        let xs = brows_btw(self.keys@, self.bsh, self.b as int, self.sv@, self.bnd@, self.t0 as int, self.t1 as int);
        &&& out.0@.len() == (1u64 << self.bsh) as int
        &&& lsums_ok(out.0@, out.1@, xs, self.keys@, self.bsh, self.b as int, self.sv@)
        &&& lsums_bounded(out.0@, out.1@, xs.len() as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.t0 as u64, self.t1 as u64)
    }

    fn run(self) -> (out: (Vec<i128>, Vec<i128>)) {
        bucket_sums(&*self.col, self.nt, self.nb, self.b, self.bsh, self.t0, self.t1, self.bnd, self.keys, self.sv)
    }
}

/// One task of the split pass, step 2: the totals of the qualifying rows of the lists `t0..t1` of bucket `b`, from
/// the bucket's local totals.
pub struct TestTask {
    pub col: Arc<Vec<Vec<Rec>>>,
    pub ls: Arc<Vec<i128>>,
    pub lc: Arc<Vec<i128>>,
    pub nt: usize,
    pub nb: usize,
    pub b: usize,
    pub bsh: u64,
    pub t0: usize,
    pub t1: usize,
    pub keys: Ghost<Seq<i64>>,
    pub sv: Ghost<StoresView>,
    pub bnd: Ghost<Seq<usize>>,
}

impl WorkerTask for TestTask {
    type Output = Result<(i128, i128), usize>;

    open spec fn pre(&self) -> bool {
        &&& agg_pre(self.col@, self.nt as int, self.nb as int, self.b as int, self.keys@, self.bsh, self.sv@, self.bnd@)
        &&& self.t0 < self.t1 <= self.nt
        &&& ltot_ok(self.ls@, self.lc@, self.keys@, self.bsh, self.b as int, self.sv@)
    }

    open spec fn post(&self, out: Result<(i128, i128), usize>) -> bool {
        part_res_ok(out, brows_btw(self.keys@, self.bsh, self.b as int, self.sv@, self.bnd@, self.t0 as int, self.t1 as int),
            self.keys@, self.sv@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.t0 as u64, self.t1 as u64)
    }

    fn run(self) -> (out: Result<(i128, i128), usize>) {
        bucket_total(&*self.col, self.nt, self.nb, self.b, self.bsh, self.t0, self.t1, self.bnd, &*self.ls, &*self.lc,
            self.keys, self.sv)
    }
}

/// Local totals of the rows `xc` added entry by entry to those of the rows `xa`: the local totals of both.
fn add_lsums(ls: &mut Vec<i128>, lc: &mut Vec<i128>, cs: &Vec<i128>, cc: &Vec<i128>, Ghost(xa): Ghost<Seq<int>>,
    Ghost(xc): Ghost<Seq<int>>, Ghost(keys): Ghost<Seq<i64>>, Ghost(bsh): Ghost<u64>, Ghost(b): Ghost<int>,
    Ghost(sv): Ghost<StoresView>)
    requires
        old(ls)@.len() == cs@.len(), sizes_ok(sv), xa.len() + xc.len() <= n_l(sv), bsh < 31,
        old(ls)@.len() == (1u64 << bsh) as int,
        lsums_ok(old(ls)@, old(lc)@, xa, keys, bsh, b, sv), lsums_bounded(old(ls)@, old(lc)@, xa.len() as int),
        lsums_ok(cs@, cc@, xc, keys, bsh, b, sv), lsums_bounded(cs@, cc@, xc.len() as int),
    ensures
        final(ls)@.len() == old(ls)@.len(),
        lsums_ok(final(ls)@, final(lc)@, xa + xc, keys, bsh, b, sv),
        lsums_bounded(final(ls)@, final(lc)@, (xa + xc).len() as int),
{
    let n = ls.len();
    let ghost a0 = ls@;
    let ghost a1 = lc@;
    let ghost m = (xa + xc).len() as int;
    proof {
        assert(n_l(sv) <= usize::MAX as int);
        assert(999_999_999_999_999 * m < 0x8000_0000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
            requires 0 <= m <= 0xffff_ffff_ffff_ffff;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == ls@.len(), n == lc@.len(), n == cs@.len(), n == cc@.len(), n == a0.len(), i <= n, m == xa.len() + xc.len(),
            999_999_999_999_999 * m < 0x8000_0000_0000_0000_0000_0000_0000_0000,
            lsums_bounded(cs@, cc@, xc.len() as int), lsums_bounded(a0, a1, xa.len() as int),
            forall|u: int| i <= u < n ==> #[trigger] ls@[u] == a0[u] && lc@[u] == a1[u],
            forall|u: int| 0 <= u < i ==> -999_999_999_999_999 * m <= #[trigger] ls@[u] <= 999_999_999_999_999 * m
                && 0 <= lc@[u] <= m && ls@[u] == a0[u] + cs@[u] && lc@[u] == a1[u] + cc@[u],
        decreases n - i,
    {
        assert(ls@[i as int] == a0[i as int] && lc@[i as int] == a1[i as int]);
        let x = ls[i] + cs[i];
        let y = lc[i] + cc[i];
        ls.set(i, x);
        lc.set(i, y);
        i = i + 1;
    }
    proof {
        assert forall|s: int| 0 <= s < keys.len() && bkt(s as usize, bsh) == b implies
            ls@[loc(s as usize, bsh) as int] as int == seq_sum(xa + xc, kqty_term(sv, #[trigger] keys[s] as int))
            && lc@[loc(s as usize, bsh) as int] as int == seq_sum(xa + xc, kcnt_term(sv, keys[s] as int)) by {
            lemma_loc_bound(s as usize, bsh);
            lemma_seq_sum_concat(xa, xc, kqty_term(sv, keys[s] as int));
            lemma_seq_sum_concat(xa, xc, kcnt_term(sv, keys[s] as int));
        }
    }
}

/// The result of the rows `xa`, then the result of the rows `xb`: the result of both.
fn add_res(cur: Result<(i128, i128), usize>, r: Result<(i128, i128), usize>, Ghost(xa): Ghost<Seq<int>>,
    Ghost(xb): Ghost<Seq<int>>, Ghost(keys): Ghost<Seq<i64>>, Ghost(sv): Ghost<StoresView>) -> (n: Result<(i128, i128), usize>)
    requires
        part_res_ok(cur, xa, keys, sv), part_res_ok(r, xb, keys, sv), domains_ok(sv), sizes_ok(sv),
        (xa + xb).len() <= n_l(sv), forall|u: int| 0 <= u < (xa + xb).len() ==> 0 <= #[trigger] (xa + xb)[u] < n_l(sv),
    ensures part_res_ok(n, xa + xb, keys, sv),
{
    match cur {
        Err(e) => Err(e),
        Ok((p0, c0)) => match r {
            Err(e) => Err(e),
            Ok((p1, c1)) => {
                proof {
                    lemma_seq_sum_concat(xa, xb, fprice(sv));
                    lemma_seq_sum_concat(xa, xb, fcnt(sv));
                    let xs = xa + xb;
                    assert forall|u: int| 0 <= u < xs.len() implies -999_999_999_999_999 <= #[trigger] (fprice(sv))(xs[u]) <= 999_999_999_999_999 by {
                        assert(num15(l_qty(sv)[xs[u]]));
                        assert(num15(l_price(sv)[xs[u]]));
                    }
                    assert forall|u: int| 0 <= u < xs.len() implies -999_999_999_999_999 <= #[trigger] (fcnt(sv))(xs[u]) <= 999_999_999_999_999 by {}
                    lemma_rows_sum_bound(xs, fprice(sv), sv);
                    lemma_rows_sum_bound(xs, fcnt(sv), sv);
                }
                Ok((p0 + p1, c0 + c1))
            },
        },
    }
}

/// The groups of the split pass, in order: entry `k` is `(bucket, t0, t1)`, the lists `t0..t1` of the bucket. The
/// buckets come in order `0..nb`, and each bucket's groups cover its lists `0..nt` in order.
pub open spec fn chain_link(ch: Seq<(usize, usize, usize)>, k: int, nt: int) -> bool {
    if (ch[k].2 as int) < nt { ch[k + 1].0 == ch[k].0 && ch[k + 1].1 == ch[k].2 }
    else { ch[k + 1].0 as int == ch[k].0 + 1 && ch[k + 1].1 == 0 }
}

pub open spec fn chain_ok(ch: Seq<(usize, usize, usize)>, nb: int, nt: int) -> bool {
    &&& ch.len() >= 1
    &&& ch[0].0 == 0 && ch[0].1 == 0
    &&& forall|k: int| 0 <= k < ch.len() ==> (#[trigger] ch[k]).1 < ch[k].2 <= nt && (ch[k].0 as int) < nb
    &&& forall|k: int| 0 <= k < ch.len() - 1 ==> #[trigger] chain_link(ch, k, nt)
    &&& ch[ch.len() - 1].2 == nt && ch[ch.len() - 1].0 == nb - 1
}

/// The chain built so far ends where `(b, t0)` continues it.
pub open spec fn chain_pre(ch: Seq<(usize, usize, usize)>, b: int, t0: int, nb: int, nt: int) -> bool {
    &&& forall|k: int| 0 <= k < ch.len() ==> (#[trigger] ch[k]).1 < ch[k].2 <= nt && (ch[k].0 as int) < nb
    &&& forall|k: int| 0 <= k < ch.len() - 1 ==> #[trigger] chain_link(ch, k, nt)
    &&& ch.len() == 0 ==> b == 0 && t0 == 0
    &&& ch.len() > 0 ==> ch[0].0 == 0 && ch[0].1 == 0
    &&& ch.len() > 0 ==> (((ch[ch.len() - 1].2 as int) < nt && ch[ch.len() - 1].0 == b && ch[ch.len() - 1].2 == t0)
            || (ch[ch.len() - 1].2 == nt && ch[ch.len() - 1].0 + 1 == b && t0 == 0))
}

/// The groups: per bucket, consecutive lists until a group holds `target` records or more (the last group of a
/// bucket takes the rest).
fn plan_chain(arcs: &Vec<Arc<Vec<Vec<Rec>>>>, nb: usize, nt: usize, target: usize) -> (ch: Vec<(usize, usize, usize)>)
    requires arcs@.len() == nb, nb >= 1, nt >= 1, target >= 1, forall|c: int| 0 <= c < nb ==> (#[trigger] arcs@[c])@.len() == nt,
    ensures chain_ok(ch@, nb as int, nt as int),
{
    let mut ch: Vec<(usize, usize, usize)> = Vec::new();
    let mut b: usize = 0;
    while b < nb
        invariant
            arcs@.len() == nb, nb >= 1, nt >= 1, target >= 1, b <= nb,
            forall|c: int| 0 <= c < nb ==> (#[trigger] arcs@[c])@.len() == nt,
            chain_pre(ch@, b as int, 0, nb as int, nt as int),
        decreases nb - b,
    {
        let col = &arcs[b];
        assert(col@.len() == nt);
        let mut t0: usize = 0;
        let mut acc: usize = 0;
        let mut t: usize = 0;
        while t < nt
            invariant
                nb >= 1, nt >= 1, target >= 1, b < nb, t <= nt, col@.len() == nt, acc < target,
                t < nt ==> t0 <= t && chain_pre(ch@, b as int, t0 as int, nb as int, nt as int),
                t == nt ==> chain_pre(ch@, b + 1, 0, nb as int, nt as int),
            decreases nt - t,
        {
            let len = col[t].len();
            t = t + 1;
            if len >= target - acc || t == nt {
                let ghost c0 = ch@;
                ch.push((b, t0, t));
                proof {
                    assert forall|k: int| 0 <= k < ch@.len() - 1 implies #[trigger] chain_link(ch@, k, nt as int) by {
                        assert(chain_pre(c0, b as int, t0 as int, nb as int, nt as int));
                        if k < c0.len() - 1 {
                            assert(chain_link(c0, k, nt as int));
                            assert(ch@[k] == c0[k] && ch@[k + 1] == c0[k + 1]);
                        } else {
                            assert(ch@[k] == c0[c0.len() - 1]);
                            assert(ch@[k + 1] == (b, t0, t));
                        }
                    }
                    assert forall|k: int| 0 <= k < ch@.len() implies (#[trigger] ch@[k]).1 < ch@[k].2 <= nt && (ch@[k].0 as int) < nb by {
                        if k < c0.len() { assert(ch@[k] == c0[k]); }
                    }
                    if c0.len() > 0 { assert(ch@[0] == c0[0]); }
                }
                t0 = t;
                acc = 0;
            } else {
                acc = acc + len;
            }
        }
        b = b + 1;
    }
    ch
}

/// The results of every bucket with each bucket's lists split into groups (`plan_chain`): per group the local
/// totals (one task each), per bucket their sum, then per group the qualifying rows (one task each), per bucket the
/// sum of its groups' results. The rows of a part with many lineitems (one slot, so one bucket) are spread over many
/// tasks.
fn split_pass(cols: Vec<Vec<Vec<Rec>>>, nt: usize, nb: usize, bsh: u64, target: usize, dispatch: &mut Dispatch,
    Ghost(keys): Ghost<Seq<i64>>, Ghost(bnd): Ghost<Seq<usize>>, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Vec<Result<(i128, i128), usize>>, WorkerFailure>)
    requires
        1 <= nt, nt == bnd.len() - 1, bnd_ok(bnd, n_l(sv) as int), target >= 1,
        1 <= nb, bsh < 31, slots_ok(keys, nb as int, bsh), domains_ok(sv), sizes_ok(sv),
        cols@.len() == nb, forall|b: int| 0 <= b < nb ==> col_ok(#[trigger] cols@[b]@, bnd, b, keys, bsh, sv),
    ensures
        r matches Ok(res) ==> res@.len() == nb && forall|b: int| 0 <= b < nb ==> bucket_res_ok(#[trigger] res@[b], keys, bsh, b, sv),
{
    let ghost cols0 = cols@;
    let ghost nl = n_l(sv) as int;
    let mut cols = cols;
    // the lists of each bucket, shared by its tasks
    let mut arcs: Vec<Arc<Vec<Vec<Rec>>>> = Vec::new();
    let mut b: usize = 0;
    while b < nb
        invariant
            cols@.len() == nb, b <= nb, nt == bnd.len() - 1,
            forall|c: int| b <= c < nb ==> #[trigger] cols@[c] == cols0[c],
            forall|c: int| 0 <= c < nb ==> col_ok(#[trigger] cols0[c]@, bnd, c, keys, bsh, sv),
            arcs@.len() == b, forall|c: int| 0 <= c < b ==> (#[trigger] arcs@[c])@ == cols0[c]@,
        decreases nb - b,
    {
        let mut col: Vec<Vec<Rec>> = Vec::new();
        cols.set_and_swap(b, &mut col);
        assert(col == cols0[b as int]);
        arcs.push(Arc::new(col));
        b = b + 1;
    }
    proof {
        assert forall|c: int| 0 <= c < nb implies (#[trigger] arcs@[c])@.len() == nt by {
            assert(col_ok(cols0[c]@, bnd, c, keys, bsh, sv));
        }
    }
    let ch = plan_chain(&arcs, nb, nt, target);
    let nk = ch.len();
    // step 1: the local totals of every group
    let mut st: Vec<SumTask> = Vec::new();
    let mut k: usize = 0;
    while k < nk
        invariant
            1 <= nt, nt == bnd.len() - 1, bnd_ok(bnd, n_l(sv) as int), 1 <= nb, bsh < 31, slots_ok(keys, nb as int, bsh),
            domains_ok(sv), sizes_ok(sv), nk == ch@.len(), chain_ok(ch@, nb as int, nt as int), k <= nk,
            arcs@.len() == nb, forall|c: int| 0 <= c < nb ==> (#[trigger] arcs@[c])@ == cols0[c]@,
            forall|c: int| 0 <= c < nb ==> col_ok(#[trigger] cols0[c]@, bnd, c, keys, bsh, sv),
            st@.len() == k,
            forall|j: int| 0 <= j < k ==> (#[trigger] st@[j]).pre() && st@[j].b == ch@[j].0 && st@[j].t0 == ch@[j].1
                && st@[j].t1 == ch@[j].2 && st@[j].keys@ == keys && st@[j].sv@ == sv && st@[j].bnd@ == bnd
                && st@[j].bsh == bsh,
        decreases nk - k,
    {
        let (b, t0, t1) = ch[k];
        assert(ch@[k as int].1 < ch@[k as int].2 <= nt && (ch@[k as int].0 as int) < nb);
        st.push(SumTask { col: arcs[b].clone(), nt, nb, b, bsh, t0, t1, keys: Ghost(keys), sv: Ghost(sv), bnd: Ghost(bnd) });
        k = k + 1;
    }
    let ghost st0 = st@;
    let sums = match fork_join(dispatch, st) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost sums0 = sums@;
    proof {
        assert forall|j: int| 0 <= j < nk implies #[trigger] st0[j].post(sums0[j]) by {}
    }
    // per bucket, the sum of its groups' local totals
    let mut sums = sums;
    let mut lsa: Vec<Arc<Vec<i128>>> = Vec::new();
    let mut lca: Vec<Arc<Vec<i128>>> = Vec::new();
    let mut accl: Vec<i128> = Vec::new();
    let mut accc: Vec<i128> = Vec::new();
    let mut k: usize = 0;
    while k < nk
        invariant
            1 <= nt, nt == bnd.len() - 1, bnd_ok(bnd, n_l(sv) as int), 1 <= nb, bsh < 31, slots_ok(keys, nb as int, bsh),
            domains_ok(sv), sizes_ok(sv), nl == n_l(sv), nk == ch@.len(), chain_ok(ch@, nb as int, nt as int), k <= nk,
            sums@.len() == nk, sums0.len() == nk,
            forall|j: int| k <= j < nk ==> #[trigger] sums@[j] == sums0[j],
            forall|j: int| 0 <= j < nk ==> (#[trigger] st0[j]).post(sums0[j]) && st0[j].b == ch@[j].0 && st0[j].t0 == ch@[j].1
                && st0[j].t1 == ch@[j].2 && st0[j].keys@ == keys && st0[j].sv@ == sv && st0[j].bnd@ == bnd && st0[j].bsh == bsh,
            k < nk ==> lsa@.len() == ch@[k as int].0, k == nk ==> lsa@.len() == nb, lca@.len() == lsa@.len(),
            forall|c: int| 0 <= c < lsa@.len() ==> ltot_ok((#[trigger] lsa@[c])@, lca@[c]@, keys, bsh, c, sv),
            k < nk && ch@[k as int].1 > 0 ==> accl@.len() == (1u64 << bsh) as int
                && lsums_ok(accl@, accc@, brows_btw(keys, bsh, ch@[k as int].0 as int, sv, bnd, 0, ch@[k as int].1 as int), keys, bsh, ch@[k as int].0 as int, sv)
                && lsums_bounded(accl@, accc@, brows_btw(keys, bsh, ch@[k as int].0 as int, sv, bnd, 0, ch@[k as int].1 as int).len() as int),
        decreases nk - k,
    {
        let (b, t0, t1) = ch[k];
        let ghost bi = b as int;
        let mut part: (Vec<i128>, Vec<i128>) = (Vec::new(), Vec::new());
        sums.set_and_swap(k, &mut part);
        assert(part == sums0[k as int]);
        assert(st0[k as int].post(part));
        let ghost xb = brows_btw(keys, bsh, bi, sv, bnd, t0 as int, t1 as int);
        proof { lemma_btw_concat(keys, bsh, bi, sv, bnd, 0, t0 as int, t1 as int); }
        if t0 == 0 {
            proof { assert(brows_btw(keys, bsh, bi, sv, bnd, 0, 0) =~= Seq::<int>::empty()); }
            let (p_l, p_c) = part;
            accl = p_l;
            accc = p_c;
            proof { assert(Seq::<int>::empty() + xb =~= xb); }
        } else {
            let ghost xa = brows_btw(keys, bsh, bi, sv, bnd, 0, t0 as int);
            add_lsums(&mut accl, &mut accc, &part.0, &part.1, Ghost(xa), Ghost(xb), Ghost(keys), Ghost(bsh), Ghost(bi), Ghost(sv));
        }
        proof {
            if k + 1 < nk { assert(chain_link(ch@, k as int, nt as int)); }
        }
        if t1 == nt {
            proof {
                lemma_btw_concat(keys, bsh, bi, sv, bnd, 0, 0, nt as int);
                lemma_lsums_total(accl@, accc@, keys, bsh, bi, sv);
            }
            let mut l1: Vec<i128> = Vec::new();
            let mut c1: Vec<i128> = Vec::new();
            std::mem::swap(&mut l1, &mut accl);
            std::mem::swap(&mut c1, &mut accc);
            let ghost la0 = lsa@;
            let ghost lc0 = lca@;
            lsa.push(Arc::new(l1));
            lca.push(Arc::new(c1));
            proof {
                assert forall|c: int| 0 <= c < lsa@.len() implies ltot_ok((#[trigger] lsa@[c])@, lca@[c]@, keys, bsh, c, sv) by {
                    if c < la0.len() { assert(lsa@[c] == la0[c] && lca@[c] == lc0[c]); }
                }
                if k + 1 == nk { assert(b + 1 == nb); }
            }
        }
        k = k + 1;
    }
    // step 2: the qualifying rows of every group; the calling thread lets go of the shared lists and totals before
    // the tasks run, so that the last task of a bucket frees them
    let tt = {
        let arcs = arcs;
        let lsa = lsa;
        let lca = lca;
        let mut tt: Vec<TestTask> = Vec::new();
        let mut k: usize = 0;
        while k < nk
            invariant
                1 <= nt, nt == bnd.len() - 1, bnd_ok(bnd, n_l(sv) as int), 1 <= nb, bsh < 31, slots_ok(keys, nb as int, bsh),
                domains_ok(sv), sizes_ok(sv), nk == ch@.len(), chain_ok(ch@, nb as int, nt as int), k <= nk,
                arcs@.len() == nb, forall|c: int| 0 <= c < nb ==> (#[trigger] arcs@[c])@ == cols0[c]@,
                forall|c: int| 0 <= c < nb ==> col_ok(#[trigger] cols0[c]@, bnd, c, keys, bsh, sv),
                lsa@.len() == nb, lca@.len() == nb,
                forall|c: int| 0 <= c < nb ==> ltot_ok((#[trigger] lsa@[c])@, lca@[c]@, keys, bsh, c, sv),
                tt@.len() == k,
                forall|j: int| 0 <= j < k ==> (#[trigger] tt@[j]).pre() && tt@[j].b == ch@[j].0 && tt@[j].t0 == ch@[j].1
                    && tt@[j].t1 == ch@[j].2 && tt@[j].keys@ == keys && tt@[j].sv@ == sv && tt@[j].bnd@ == bnd
                    && tt@[j].bsh == bsh,
            decreases nk - k,
        {
            let (b, t0, t1) = ch[k];
            assert(ch@[k as int].1 < ch@[k as int].2 <= nt && (ch@[k as int].0 as int) < nb);
            tt.push(TestTask { col: arcs[b].clone(), ls: lsa[b].clone(), lc: lca[b].clone(), nt, nb, b, bsh, t0, t1,
                keys: Ghost(keys), sv: Ghost(sv), bnd: Ghost(bnd) });
            k = k + 1;
        }
        tt
    };
    let ghost tt0 = tt@;
    let res = match fork_join(dispatch, tt) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|j: int| 0 <= j < nk implies #[trigger] tt0[j].post(res@[j]) by {}
    }
    // per bucket, the sum of its groups' results
    let mut out: Vec<Result<(i128, i128), usize>> = Vec::new();
    let mut cur: Result<(i128, i128), usize> = Ok((0, 0));
    let mut k: usize = 0;
    while k < nk
        invariant
            1 <= nt, nt == bnd.len() - 1, bnd_ok(bnd, n_l(sv) as int), 1 <= nb, domains_ok(sv), sizes_ok(sv), nl == n_l(sv),
            nk == ch@.len(), chain_ok(ch@, nb as int, nt as int), k <= nk, res@.len() == nk,
            forall|j: int| 0 <= j < nk ==> (#[trigger] tt0[j]).post(res@[j]) && tt0[j].b == ch@[j].0 && tt0[j].t0 == ch@[j].1
                && tt0[j].t1 == ch@[j].2 && tt0[j].keys@ == keys && tt0[j].sv@ == sv && tt0[j].bnd@ == bnd && tt0[j].bsh == bsh,
            k < nk ==> out@.len() == ch@[k as int].0, k == nk ==> out@.len() == nb,
            forall|c: int| 0 <= c < out@.len() ==> bucket_res_ok(#[trigger] out@[c], keys, bsh, c, sv),
            k < nk ==> part_res_ok(cur, brows_btw(keys, bsh, ch@[k as int].0 as int, sv, bnd, 0, ch@[k as int].1 as int), keys, sv),
        decreases nk - k,
    {
        let (b, t0, t1) = ch[k];
        let ghost bi = b as int;
        let ghost xa = brows_btw(keys, bsh, bi, sv, bnd, 0, t0 as int);
        let ghost xb = brows_btw(keys, bsh, bi, sv, bnd, t0 as int, t1 as int);
        assert(tt0[k as int].post(res@[k as int]));
        proof {
            lemma_btw_concat(keys, bsh, bi, sv, bnd, 0, t0 as int, t1 as int);
        }
        let next = add_res(cur, res[k], Ghost(xa), Ghost(xb), Ghost(keys), Ghost(sv));
        proof {
            if k + 1 < nk { assert(chain_link(ch@, k as int, nt as int)); }
        }
        if t1 == nt {
            proof { lemma_btw_concat(keys, bsh, bi, sv, bnd, 0, 0, nt as int); }
            let ghost o0 = out@;
            out.push(next);
            cur = Ok((0, 0));
            proof {
                assert forall|c: int| 0 <= c < out@.len() implies bucket_res_ok(#[trigger] out@[c], keys, bsh, c, sv) by {
                    if c < o0.len() { assert(out@[c] == o0[c]); }
                }
                if k + 1 < nk {
                    assert(brows_btw(keys, bsh, ch@[k + 1].0 as int, sv, bnd, 0, 0) =~= Seq::<int>::empty());
                }
                if k + 1 == nk { assert(b + 1 == nb); }
            }
        } else {
            cur = next;
        }
        k = k + 1;
    }
    Ok(out)
}

/// The results of every bucket, in `nb` tasks.
pub fn agg_pass(outs: Vec<Vec<Vec<Rec>>>, nt: usize, nb: usize, bsh: u64, workers: usize, dispatch: &mut Dispatch,
    Ghost(keys): Ghost<Seq<i64>>, Ghost(bnd): Ghost<Seq<usize>>, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Vec<Result<(i128, i128), usize>>, WorkerFailure>)
    requires
        1 <= nt, nt == bnd.len() - 1, bnd_ok(bnd, n_l(sv) as int), 1 <= workers <= MAX_WORKERS,
        1 <= nb, bsh < 31, scan_ok(outs@, bnd, nb as int, keys, bsh, sv), slots_ok(keys, nb as int, bsh),
        domains_ok(sv), sizes_ok(sv),
    ensures
        r matches Ok(res) ==> res@.len() == nb && forall|b: int| 0 <= b < nb ==> bucket_res_ok(#[trigger] res@[b], keys, bsh, b, sv),
{
    let mut cols = by_bucket(outs, nb, Ghost(bnd), Ghost(keys), Ghost(bsh), Ghost(sv));
    // the records of the largest bucket and of all buckets (counted up to usize::MAX)
    let mut total: usize = 0;
    let mut big: usize = 0;
    let mut b: usize = 0;
    while b < nb
        invariant cols@.len() == nb, b <= nb,
        decreases nb - b,
    {
        let col = &cols[b];
        let n2 = col.len();
        let mut rb: usize = 0;
        let mut t: usize = 0;
        while t < n2
            invariant col@.len() == n2, t <= n2,
            decreases n2 - t,
        {
            let len = col[t].len();
            rb = if len <= usize::MAX - rb { rb + len } else { usize::MAX };
            t = t + 1;
        }
        total = if rb <= usize::MAX - total { total + rb } else { usize::MAX };
        if rb > big {
            big = rb;
        }
        b = b + 1;
    }
    // skew: a bucket with more than twice a worker's share of the records and four times the average bucket; then
    // the buckets' lists are split into groups of at least half a share (buckets of even size stay one task each:
    // there are about as many buckets as workers)
    let share = total / (2 * workers);
    let target = if share > MIN_GROUP_RECS { share } else { MIN_GROUP_RECS };
    if workers > 1 && big / 2 > target && big / 4 > total / nb {
        return split_pass(cols, nt, nb, bsh, target, dispatch, Ghost(keys), Ghost(bnd), Ghost(sv));
    }
    let ghost cols0 = cols@;
    let mut tasks: Vec<AggTask> = Vec::new();
    let mut b: usize = 0;
    while b < nb
        invariant
            1 <= nt, nt == bnd.len() - 1, bnd_ok(bnd, n_l(sv) as int),
            1 <= nb, bsh < 31, slots_ok(keys, nb as int, bsh), domains_ok(sv), sizes_ok(sv),
            cols@.len() == nb, forall|c: int| b <= c < nb ==> #[trigger] cols@[c] == cols0[c],
            forall|c: int| 0 <= c < nb ==> col_ok(#[trigger] cols0[c]@, bnd, c, keys, bsh, sv),
            b <= nb, tasks@.len() == b,
            forall|u: int| 0 <= u < b ==> (#[trigger] tasks@[u]).pre() && tasks@[u].b == u && tasks@[u].bsh == bsh
                && tasks@[u].keys@ == keys && tasks@[u].sv@ == sv && tasks@[u].bnd@ == bnd,
        decreases nb - b,
    {
        let mut col: Vec<Vec<Rec>> = Vec::new();
        cols.set_and_swap(b, &mut col);
        assert(col == cols0[b as int]);
        tasks.push(AggTask { col, nt, nb, b, bsh, keys: Ghost(keys), sv: Ghost(sv), bnd: Ghost(bnd) });
        b = b + 1;
    }
    let ghost tasks0 = tasks@;
    let res = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|u: int| 0 <= u < nb implies bucket_res_ok(#[trigger] res@[u], keys, bsh, u, sv) by {
            assert(tasks0[u].post(res@[u]));
        }
    }
    Ok(res)
}

// ------------------------------------------------------------------------------------------------ the merge

/// The bucket terms of row `l`: `f(l)` summed over the buckets `0..nb` whose rows hold `l`.
pub open spec fn bpt(nb: int, keys: Seq<i64>, bsh: u64, sv: StoresView, f: spec_fn(int) -> int, l: int) -> int
    decreases nb,
{
    if nb <= 0 { 0 } else { bpt(nb - 1, keys, bsh, sv, f, l) + guard(inbkt(keys, bsh, nb - 1, sv), f)(l) }
}

/// The bucket terms as a row function.
pub open spec fn bptf(nb: int, keys: Seq<i64>, bsh: u64, sv: StoresView, f: spec_fn(int) -> int) -> spec_fn(int) -> int {
    |l: int| bpt(nb, keys, bsh, sv, f, l)
}

/// The bucket sums `0..nb` over the rows `0..hi`.
pub open spec fn bsum(nb: int, hi: int, keys: Seq<i64>, bsh: u64, sv: StoresView, f: spec_fn(int) -> int) -> int
    decreases nb,
{
    if nb <= 0 { 0 } else { bsum(nb - 1, hi, keys, bsh, sv, f) + range_sum(0, hi, guard(inbkt(keys, bsh, nb - 1, sv), f)) }
}

/// One row more in every bucket sum.
proof fn lemma_bsum_step(nb: int, hi: int, keys: Seq<i64>, bsh: u64, sv: StoresView, f: spec_fn(int) -> int)
    requires hi >= 1,
    ensures bsum(nb, hi, keys, bsh, sv, f) == bsum(nb, hi - 1, keys, bsh, sv, f) + bpt(nb, keys, bsh, sv, f, hi - 1),
    decreases nb,
{
    if nb > 0 {
        lemma_bsum_step(nb - 1, hi, keys, bsh, sv, f);
    }
}

/// No rows: every bucket sum is 0.
proof fn lemma_bsum_zero(nb: int, keys: Seq<i64>, bsh: u64, sv: StoresView, f: spec_fn(int) -> int)
    ensures bsum(nb, 0, keys, bsh, sv, f) == 0,
    decreases nb,
{
    if nb > 0 {
        lemma_bsum_zero(nb - 1, keys, bsh, sv, f);
    }
}

/// A listed row (slot `s`) counts `f(l)` once, in its slot's bucket.
proof fn lemma_bpt_in(nb: int, nb0: int, keys: Seq<i64>, bsh: u64, sv: StoresView, f: spec_fn(int) -> int, l: int, s: int)
    requires slots_ok(keys, nb0, bsh), 0 <= s < keys.len(), keys[s] == l_pkey(sv)[l],
    ensures bpt(nb, keys, bsh, sv, f, l) == if bkt(s as usize, bsh) < nb { f(l) } else { 0 },
    decreases nb,
{
    if nb > 0 {
        lemma_bpt_in(nb - 1, nb0, keys, bsh, sv, f, l, s);
        lemma_inbkt_slot(keys, nb0, bsh, sv, l, s, nb - 1);
    }
}

/// A row whose key is not listed counts nothing.
proof fn lemma_bpt_out(nb: int, keys: Seq<i64>, bsh: u64, sv: StoresView, f: spec_fn(int) -> int, l: int)
    requires !contains_key(keys, l_pkey(sv)[l]),
    ensures bpt(nb, keys, bsh, sv, f, l) == 0,
    decreases nb,
{
    if nb > 0 {
        lemma_bpt_out(nb - 1, keys, bsh, sv, f, l);
        lemma_inbkt_none(keys, bsh, sv, l, nb - 1);
    }
}

/// The row terms of the buckets `0..b`: `f(l)` or 0.
proof fn lemma_bpt_term(b: int, nb: int, keys: Seq<i64>, bsh: u64, sv: StoresView, f: spec_fn(int) -> int, l: int)
    requires slots_ok(keys, nb, bsh), b <= nb,
    ensures
        bpt(b, keys, bsh, sv, f, l) == f(l) || bpt(b, keys, bsh, sv, f, l) == 0,
        b == nb ==> bpt(b, keys, bsh, sv, f, l) == guard(inrow(keys, sv), f)(l),
{
    if contains_key(keys, l_pkey(sv)[l]) {
        let s = choose|s: int| 0 <= s < keys.len() && #[trigger] keys[s] == l_pkey(sv)[l];
        lemma_bpt_in(b, nb, keys, bsh, sv, f, l, s);
        assert(bkt(s as usize, bsh) < nb);
    } else {
        lemma_bpt_out(b, keys, bsh, sv, f, l);
    }
}

/// The bucket sums `0..b` are the range sum of the row terms.
proof fn lemma_bsum_rows(b: int, hi: int, keys: Seq<i64>, bsh: u64, sv: StoresView, f: spec_fn(int) -> int)
    requires hi >= 0,
    ensures bsum(b, hi, keys, bsh, sv, f) == range_sum(0, hi, bptf(b, keys, bsh, sv, f)),
    decreases hi,
{
    if hi == 0 {
        lemma_bsum_zero(b, keys, bsh, sv, f);
    } else {
        lemma_bsum_rows(b, hi - 1, keys, bsh, sv, f);
        lemma_bsum_step(b, hi, keys, bsh, sv, f);
    }
}

/// A range sum of terms bounded by `m` is bounded by `m` per row.
proof fn lemma_range_sum_bound(hi: int, g: spec_fn(int) -> int, m: int)
    requires hi >= 0, m >= 0, forall|l: int| 0 <= l < hi ==> -m <= #[trigger] g(l) <= m,
    ensures -(m * hi) <= range_sum(0, hi, g) <= m * hi,
    decreases hi,
{
    if hi > 0 {
        lemma_range_sum_bound(hi - 1, g, m);
        assert(m * hi == m * (hi - 1) + m) by (nonlinear_arith);
    }
}

/// The bucket sums `0..b` of the price or count terms stay far inside `i128`.
pub proof fn lemma_bsum_bound(b: int, nb: int, keys: Seq<i64>, bsh: u64, sv: StoresView, f: spec_fn(int) -> int)
    requires
        slots_ok(keys, nb, bsh), 0 <= b <= nb, sizes_ok(sv),
        forall|l: int| 0 <= l < n_l(sv) ==> -999_999_999_999_999 <= #[trigger] f(l) <= 999_999_999_999_999,
    ensures -sum_bound() < bsum(b, n_l(sv) as int, keys, bsh, sv, f) < sum_bound(),
        sum_bound() < 0x8000_0000_0000_0000_0000_0000_0000_0000,
{
    let nl = n_l(sv) as int;
    let g = bptf(b, keys, bsh, sv, f);
    lemma_bsum_rows(b, nl, keys, bsh, sv, f);
    assert forall|l: int| 0 <= l < nl implies -999_999_999_999_999 <= #[trigger] g(l) <= 999_999_999_999_999 by {
        lemma_bpt_term(b, nb, keys, bsh, sv, f, l);
    }
    lemma_range_sum_bound(nl, g, 999_999_999_999_999);
    lemma_sum_bound_small();
    assert(nl <= usize::MAX as int);
    assert(usize::MAX as int <= 0xffff_ffff_ffff_ffff);
    assert(999_999_999_999_999 * nl < sum_bound()) by (nonlinear_arith) requires 0 <= nl <= 0xffff_ffff_ffff_ffff;
}

/// The bucket sums of all buckets are the sum over all listed rows.
pub proof fn lemma_bsum_total(nb: int, keys: Seq<i64>, bsh: u64, sv: StoresView, f: spec_fn(int) -> int)
    requires slots_ok(keys, nb, bsh), nb >= 0,
    ensures bsum(nb, n_l(sv) as int, keys, bsh, sv, f) == seq_sum(range_filter(0, n_l(sv) as int, inrow(keys, sv)), f),
{
    let nl = n_l(sv) as int;
    lemma_bsum_rows(nb, nl, keys, bsh, sv, f);
    assert forall|l: int| 0 <= l < nl implies #[trigger] bptf(nb, keys, bsh, sv, f)(l) == guard(inrow(keys, sv), f)(l) by {
        lemma_bpt_term(nb, nb, keys, bsh, sv, f, l);
    }
    lemma_range_sum_ext(0, nl, bptf(nb, keys, bsh, sv, f), guard(inrow(keys, sv), f));
    lemma_sum_range_filter(0, nl, inrow(keys, sv), f);
}

/// The step of the merge: a bucket's sum is its guarded range sum.
pub proof fn lemma_bucket_sum(keys: Seq<i64>, bsh: u64, b: int, sv: StoresView, f: spec_fn(int) -> int)
    ensures seq_sum(brows(keys, bsh, b, sv), f) == range_sum(0, n_l(sv) as int, guard(inbkt(keys, bsh, b, sv), f)),
{
    lemma_sum_range_filter(0, n_l(sv) as int, inbkt(keys, bsh, b, sv), f);
}

/// The totals of all buckets: the price sum and count of every qualifying listed row.
pub fn merge_buckets(res: &Vec<Result<(i128, i128), usize>>, nb: usize, bsh: u64,
    Ghost(keys): Ghost<Seq<i64>>, Ghost(sv): Ghost<StoresView>) -> (r: Result<(i128, i128), usize>)
    requires
        res@.len() == nb, slots_ok(keys, nb as int, bsh), domains_ok(sv), sizes_ok(sv),
        forall|b: int| 0 <= b < nb ==> bucket_res_ok(#[trigger] res@[b], keys, bsh, b, sv),
    ensures
        r matches Ok(x) ==> x.0 as int == seq_sum(range_filter(0, n_l(sv) as int, inrow(keys, sv)), fprice(sv))
            && x.1 as int == seq_sum(range_filter(0, n_l(sv) as int, inrow(keys, sv)), fcnt(sv)),
        r matches Err(s) ==> s < keys.len() && kcnt(sv, keys[s as int] as int) > 0
            && !num_div_fits(ksum(sv, keys[s as int] as int), 2, kcnt(sv, keys[s as int] as int), 0),
{
    let ghost nl = n_l(sv) as int;
    proof {
        assert forall|l: int| 0 <= l < nl implies -999_999_999_999_999 <= #[trigger] (fprice(sv))(l) <= 999_999_999_999_999 by {
            assert(0 <= l < n_l(sv));
            assert(num15(l_qty(sv)[l]));
            assert(num15(l_price(sv)[l]));
        }
        assert forall|l: int| 0 <= l < nl implies -999_999_999_999_999 <= #[trigger] (fcnt(sv))(l) <= 999_999_999_999_999 by {}
    }
    let mut tot: i128 = 0;
    let mut cnt: i128 = 0;
    let mut b: usize = 0;
    while b < nb
        invariant
            res@.len() == nb, slots_ok(keys, nb as int, bsh), domains_ok(sv), sizes_ok(sv), nl == n_l(sv), b <= nb,
            forall|u: int| 0 <= u < nb ==> bucket_res_ok(#[trigger] res@[u], keys, bsh, u, sv),
            forall|l: int| 0 <= l < nl ==> -999_999_999_999_999 <= #[trigger] (fprice(sv))(l) <= 999_999_999_999_999,
            forall|l: int| 0 <= l < nl ==> -999_999_999_999_999 <= #[trigger] (fcnt(sv))(l) <= 999_999_999_999_999,
            tot as int == bsum(b as int, nl, keys, bsh, sv, fprice(sv)),
            cnt as int == bsum(b as int, nl, keys, bsh, sv, fcnt(sv)),
        decreases nb - b,
    {
        match res[b] {
            Ok((p, c)) => {
                proof {
                    assert(bucket_res_ok(res@[b as int], keys, bsh, b as int, sv));
                    lemma_bucket_sum(keys, bsh, b as int, sv, fprice(sv));
                    lemma_bucket_sum(keys, bsh, b as int, sv, fcnt(sv));
                    lemma_bsum_bound(b + 1, nb as int, keys, bsh, sv, fprice(sv));
                    lemma_bsum_bound(b + 1, nb as int, keys, bsh, sv, fcnt(sv));
                }
                tot = tot + p;
                cnt = cnt + c;
            },
            Err(s) => {
                proof { assert(bucket_res_ok(res@[b as int], keys, bsh, b as int, sv)); }
                return Err(s);
            },
        }
        b = b + 1;
    }
    proof {
        lemma_bsum_total(nb as int, keys, bsh, sv, fprice(sv));
        lemma_bsum_total(nb as int, keys, bsh, sv, fcnt(sv));
    }
    Ok((tot, cnt))
}

} // verus!
