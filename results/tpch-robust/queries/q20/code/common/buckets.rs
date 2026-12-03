//! Row triples kept in hashed key buckets: bucket `u` of `nb` holds the rows whose key `k` (first value of the triple)
//! has `bk(k, bm) == u`, the high 32 bits of `k` times the multiplier carried by `bm`, scaled to `nb` (a multiplicative
//! hash; the caller picks the multiplier from a sample of the keys, so keys chosen against one multiplier still spread;
//! only many rows of one key share a bucket).
//!
//! Layout: a list of `n` triples describing rows `rows` (`trip_at`): triple `t` at elements `base + 3 t ..= base + 3 t + 2`
//! is `(ka[rows[t]], kb[rows[t]], kc(rows[t]))` for two `i64` columns `ka`, `kb` and a value function `kc`.
//! `partition` copies such a flat list into exact-size bucket regions (`oregions_ok`): it counts the rows of every
//! bucket, lays the regions out by their counts, then appends each row's triple to its region; region `u` holds the
//! rows of bucket `u` in list order. The regions are as large as the data needs, so they never overflow.
use vstd::prelude::*;
use crate::agent::common::selection::*;

verus! {

/// The bucket count carried by a bucket parameter `bm` (its low byte).
pub open spec fn bnb(bm: u64) -> u64 { bm & 0xFFu64 }

/// The hash multiplier carried by `bm`: `bm` with its low byte set to 1 (odd).
pub open spec fn bmul(bm: u64) -> u64 { (bm & 0xFFFF_FFFF_FFFF_FF00u64) | 1u64 }

/// The bucket of key `v` among `bnb(bm)` buckets: the high 32 bits of `v * bmul(bm)` (64-bit patterns, wrapping),
/// times `bnb(bm)`, over 2^32. Opaque: only `lemma_bk_bound` and `bucket_of` look inside.
#[verifier::opaque]
pub open spec fn bk(v: i64, bm: u64) -> int {
    (((v as u64).wrapping_mul(bmul(bm)) >> 32u64) as int) * (bnb(bm) as int) / 0x1_0000_0000
}

/// Buckets lie in `[0, bnb(bm))`.
pub proof fn lemma_bk_bound(v: i64, bm: u64)
    requires 1 <= bnb(bm) <= 64,
    ensures 0 <= bk(v, bm) < bnb(bm),
{
    reveal(bk);
    let x = (v as u64).wrapping_mul(bmul(bm));
    let h = x >> 32u64;
    let nb = bnb(bm);
    assert(h < 0x1_0000_0000u64) by (bit_vector) requires h == x >> 32u64;
    let hi = h as int;
    assert(0 <= hi * (nb as int) < 0x1_0000_0000 * (nb as int)) by (nonlinear_arith) requires 0 <= hi < 0x1_0000_0000, 1 <= nb;
    assert(hi * (nb as int) / 0x1_0000_0000 < nb as int) by (nonlinear_arith)
        requires 0 <= hi * (nb as int) < 0x1_0000_0000 * (nb as int);
    assert(0 <= hi * (nb as int) / 0x1_0000_0000) by (nonlinear_arith) requires 0 <= hi * (nb as int);
}

/// Buckets are not negative.
pub proof fn lemma_bk_nonneg(v: i64, bm: u64)
    requires 1 <= bnb(bm) <= 64,
    ensures 0 <= bk(v, bm),
{
    lemma_bk_bound(v, bm);
}

/// The bucket parameter of `nb` buckets and the multiplier `mul` (its low byte replaced): every key has a bucket
/// below `nb`.
pub fn bucket_mult(nb: usize, mul: u64) -> (bm: u64)
    requires 1 <= nb <= 64,
    ensures bnb(bm) == nb as u64, forall|v: i64| #[trigger] bk(v, bm) < nb && 0 <= bk(v, bm),
{
    let x = nb as u64;
    let bm = (mul & 0xFFFF_FFFF_FFFF_FF00u64) | x;
    assert(bm & 0xFFu64 == x) by (bit_vector) requires bm == (mul & 0xFFFF_FFFF_FFFF_FF00u64) | x, x < 256u64;
    proof {
        assert forall|v: i64| #[trigger] bk(v, bm) < nb && 0 <= bk(v, bm) by { lemma_bk_bound(v, bm); }
    }
    bm
}

/// The bucket of key `v` (`no_unwind`).
#[inline(always)]
pub fn bucket_of(v: i64, bm: u64) -> (r: usize)
    requires 1 <= bnb(bm) <= 64,
    ensures r as int == bk(v, bm), r < bnb(bm),
    no_unwind
{
    proof { reveal(bk); lemma_bk_bound(v, bm); }
    let mul = (bm & 0xFFFF_FFFF_FFFF_FF00u64) | 1u64;
    let nb = bm & 0xFFu64;
    let x = (v as u64).wrapping_mul(mul);
    let h = x >> 32u64;
    assert(h < 0x1_0000_0000u64) by (bit_vector) requires h == x >> 32u64;
    assert(h * nb < 0x40_0000_0000u64) by (nonlinear_arith) requires h < 0x1_0000_0000u64, nb <= 64;
    let p = h * nb;
    let r = p >> 32u64;
    assert(p >> 32u64 == p / 0x1_0000_0000u64) by (bit_vector);
    assert(r < 64);
    r as usize
}

/// Row `r`'s key `ka[r]` lies in bucket `u`.
pub open spec fn kbucket(ka: Seq<i64>, bm: u64, u: int) -> spec_fn(int) -> bool { |r: int| bk(ka[r], bm) == u }

/// The `n` triples from element `base` on describe the rows `rows`.
pub open spec fn trip_at(buf: Seq<i64>, base: int, n: int, ka: Seq<i64>, kb: Seq<i64>, kc: spec_fn(int) -> int, rows: Seq<int>) -> bool {
    &&& n == rows.len() && 0 <= base && base + 3 * n <= buf.len()
    &&& forall|t: int| 0 <= t < n ==> buf[base + 3 * t] == ka[#[trigger] rows[t]] && buf[base + 3 * t + 1] == kb[rows[t]]
            && buf[base + 3 * t + 2] as int == kc(rows[t])
}

/// Writes outside a list's elements keep it.
pub proof fn lemma_trip_frame(b0: Seq<i64>, b1: Seq<i64>, base: int, n: int, ka: Seq<i64>, kb: Seq<i64>, kc: spec_fn(int) -> int,
    rows: Seq<int>, w: int)
    requires
        trip_at(b0, base, n, ka, kb, kc, rows), b1.len() == b0.len(),
        forall|i: int| 0 <= i < b0.len() && !(w <= i < w + 3) ==> b1[i] == b0[i],
        base + 3 * n <= w || w + 3 <= base,
    ensures trip_at(b1, base, n, ka, kb, kc, rows),
{
    assert forall|t: int| 0 <= t < n implies b1[base + 3 * t] == ka[#[trigger] rows[t]] && b1[base + 3 * t + 1] == kb[rows[t]]
        && b1[base + 3 * t + 2] as int == kc(rows[t]) by {
        assert(b1[base + 3 * t] == b0[base + 3 * t]);
        assert(b1[base + 3 * t + 1] == b0[base + 3 * t + 1]);
        assert(b1[base + 3 * t + 2] == b0[base + 3 * t + 2]);
    }
}

/// Writing row `r`'s triple right after a list extends it by `r`.
pub proof fn lemma_trip_push(b0: Seq<i64>, b1: Seq<i64>, base: int, n: int, ka: Seq<i64>, kb: Seq<i64>, kc: spec_fn(int) -> int,
    rows: Seq<int>, r: int)
    requires
        trip_at(b0, base, n, ka, kb, kc, rows), b1.len() == b0.len(), base + 3 * n + 3 <= b0.len(),
        forall|i: int| 0 <= i < base + 3 * n ==> b1[i] == b0[i],
        b1[base + 3 * n] == ka[r], b1[base + 3 * n + 1] == kb[r], b1[base + 3 * n + 2] as int == kc(r),
    ensures trip_at(b1, base, n + 1, ka, kb, kc, rows.push(r)),
{
    let rs = rows.push(r);
    assert forall|t: int| 0 <= t < n + 1 implies b1[base + 3 * t] == ka[#[trigger] rs[t]] && b1[base + 3 * t + 1] == kb[rs[t]]
        && b1[base + 3 * t + 2] as int == kc(rs[t]) by {
        if t < n {
            assert(rs[t] == rows[t]);
            assert(b1[base + 3 * t] == b0[base + 3 * t]);
            assert(b1[base + 3 * t + 1] == b0[base + 3 * t + 1]);
            assert(b1[base + 3 * t + 2] == b0[base + 3 * t + 2]);
        } else {
            assert(rs[t] == r);
        }
    }
}

/// Append row `r`'s triple `(a, b, c)` to a flat list of `n` triples.
#[inline(always)]
pub fn trip_push(flat: &mut Vec<i64>, n: usize, a: i64, b: i64, c: i64, Ghost(ka): Ghost<Seq<i64>>, Ghost(kb): Ghost<Seq<i64>>,
    Ghost(kc): Ghost<spec_fn(int) -> int>, Ghost(rows): Ghost<Seq<int>>, Ghost(r): Ghost<int>)
    requires trip_at(old(flat)@, 0, n as int, ka, kb, kc, rows), old(flat)@.len() == 3 * n, a == ka[r], b == kb[r], c as int == kc(r),
    ensures trip_at(final(flat)@, 0, n + 1, ka, kb, kc, rows.push(r)), final(flat)@.len() == 3 * n + 3,
{
    let ghost b0 = flat@;
    flat.push(a);
    flat.push(b);
    flat.push(c);
    proof {
        let rs = rows.push(r);
        assert forall|t: int| 0 <= t < n + 1 implies flat@[0 + 3 * t] == ka[#[trigger] rs[t]] && flat@[0 + 3 * t + 1] == kb[rs[t]]
            && flat@[0 + 3 * t + 2] as int == kc(rs[t]) by {
            if t < n {
                assert(rs[t] == rows[t]);
                assert(flat@[3 * t] == b0[3 * t]);
                assert(flat@[3 * t + 1] == b0[3 * t + 1]);
                assert(flat@[3 * t + 2] == b0[3 * t + 2]);
            } else {
                assert(rs[t] == r);
            }
        }
    }
}

/// Offsets `off[0..=nb]` and counts: region `u` starts at element `3 off[u]` and holds the list `seqs(u)`, `cnt[u]`
/// triples, at most `off[u + 1] - off[u]`.
pub open spec fn oregions_ok(out: Seq<i64>, off: Seq<usize>, cnt: Seq<usize>, nb: int, ka: Seq<i64>, kb: Seq<i64>,
    kc: spec_fn(int) -> int, seqs: spec_fn(int) -> Seq<int>) -> bool {
    &&& off.len() > nb && cnt.len() >= nb
    &&& forall|u: int| 0 <= u < nb ==> #[trigger] cnt[u] as int <= off[u + 1] - off[u]
    &&& forall|u: int| 0 <= u < nb ==> trip_at(out, 3 * off[u], #[trigger] cnt[u] as int, ka, kb, kc, seqs(u))
}

/// Ascending offsets.
pub open spec fn off_mono(off: Seq<usize>, nb: int) -> bool {
    &&& off.len() > nb
    &&& forall|u: int, w: int| 0 <= u <= w <= nb ==> #[trigger] off[u] <= #[trigger] off[w]
}

/// The rows of list `rs` whose key lies in bucket `u`, per bucket.
pub open spec fn part_seqs(rs: Seq<int>, ka: Seq<i64>, bm: u64) -> spec_fn(int) -> Seq<int> {
    |u: int| seq_filter(rs, kbucket(ka, bm, u))
}

/// The bucket regions of the flat list `flat[0 .. 3 n]` of the rows `rs` (`no_unwind`): `(out, off, cnt)`, region `u`
/// the rows of bucket `u` in list order. `None` only when a count would not fit `usize` (or a region overflows, which
/// the counts exclude).
pub fn partition(flat: &Vec<i64>, n: usize, nb: usize, bm: u64, Ghost(ka): Ghost<Seq<i64>>, Ghost(kb): Ghost<Seq<i64>>,
    Ghost(kc): Ghost<spec_fn(int) -> int>, Ghost(rs): Ghost<Seq<int>>) -> (r: Option<(Vec<i64>, Vec<usize>, Vec<usize>)>)
    requires trip_at(flat@, 0, n as int, ka, kb, kc, rs), 1 <= nb <= 64, bnb(bm) == nb as u64,
    ensures r matches Some(o) ==> oregions_ok(o.0@, o.1@, o.2@, nb as int, ka, kb, kc, part_seqs(rs, ka, bm)),
{
    if n > usize::MAX / 3 {
        return None;
    }
    // the count of every bucket
    let mut count: Vec<usize> = vec![0usize; nb];
    let mut t: usize = 0;
    while t < n
        invariant
            trip_at(flat@, 0, n as int, ka, kb, kc, rs), 3 * n <= flat@.len(), n <= usize::MAX / 3, 1 <= nb <= 64, bnb(bm) == nb as u64, t <= n, count@.len() == nb,
            forall|u: int| 0 <= u < nb ==> #[trigger] count@[u] <= t,
        decreases n - t,
    {
        let bu = bucket_of(flat[3 * t], bm);
        count[bu] = count[bu] + 1;
        t = t + 1;
    }
    // the offsets
    let lim: usize = usize::MAX / 3;
    let mut off: Vec<usize> = Vec::with_capacity(nb + 1);
    off.push(0);
    let mut acc: usize = 0;
    let mut u: usize = 0;
    while u < nb
        invariant
            u <= nb, count@.len() == nb, off@.len() == u + 1, acc == off@[u as int], acc <= lim, lim == usize::MAX / 3,
            forall|a: int, w: int| 0 <= a <= w <= u ==> #[trigger] off@[a] <= #[trigger] off@[w],
        decreases nb - u,
    {
        if count[u] > lim - acc {
            return None;
        }
        acc = acc + count[u];
        let ghost o0 = off@;
        off.push(acc);
        proof {
            assert forall|a: int, w: int| 0 <= a <= w <= u + 1 implies #[trigger] off@[a] <= #[trigger] off@[w] by {
                if w == u + 1 && a < w { assert(off@[a] == o0[a]); assert(o0[a] <= o0[u as int]); }
                if w <= u { assert(off@[a] == o0[a] && off@[w] == o0[w]); }
            }
        }
        u = u + 1;
    }
    let total = acc;
    let olen = 3 * total;
    let mut out: Vec<i64> = vec![0i64; olen];
    let mut cnt: Vec<usize> = vec![0usize; nb];
    let ghost seqs = part_seqs(rs, ka, bm);
    proof {
        assert forall|b: int| 0 <= b < nb implies #[trigger] cnt@[b] as int <= off@[b + 1] - off@[b]
            && trip_at(out@, 3 * off@[b], cnt@[b] as int, ka, kb, kc, seq_filter(rs.take(0), kbucket(ka, bm, b))) by {
            assert(off@[b] <= off@[b + 1]);
            assert(off@[b + 1] <= off@[nb as int]);
            assert(rs.take(0) =~= Seq::<int>::empty());
        }
    }
    let mut t: usize = 0;
    while t < n
        invariant
            trip_at(flat@, 0, n as int, ka, kb, kc, rs), 3 * n <= flat@.len(), n <= usize::MAX / 3, 1 <= nb <= 64, bnb(bm) == nb as u64, t <= n,
            off_mono(off@, nb as int), off@[nb as int] == total, olen == 3 * total, out@.len() == olen, cnt@.len() == nb,
            forall|b: int| 0 <= b < nb ==> #[trigger] cnt@[b] as int <= off@[b + 1] - off@[b]
                && trip_at(out@, 3 * off@[b], cnt@[b] as int, ka, kb, kc, seq_filter(rs.take(t as int), kbucket(ka, bm, b))),
        decreases n - t,
    {
        let a = flat[3 * t];
        let b2 = flat[3 * t + 1];
        let c = flat[3 * t + 2];
        let bu = bucket_of(a, bm);
        let k = cnt[bu];
        if k >= off[bu + 1] - off[bu] {
            return None;
        }
        let ghost r = rs[t as int];
        proof {
            assert(off@[bu as int] <= off@[bu as int + 1]);
            assert(off@[bu as int + 1] <= off@[nb as int]);
        }
        let pos = 3 * (off[bu] + k);
        let ghost o0 = out@;
        let ghost c0 = cnt@;
        out[pos] = a;
        out[pos + 1] = b2;
        out[pos + 2] = c;
        cnt[bu] = k + 1;
        proof {
            lemma_take_step(rs, t as int);
            assert forall|b: int| 0 <= b < nb implies #[trigger] cnt@[b] as int <= off@[b + 1] - off@[b]
                && trip_at(out@, 3 * off@[b], cnt@[b] as int, ka, kb, kc, seq_filter(rs.take(t as int + 1), kbucket(ka, bm, b))) by {
                let q = kbucket(ka, bm, b);
                lemma_seq_filter_push(rs.take(t as int), r, q);
                assert(q(r) == (b == bu as int));
                if b == bu as int {
                    lemma_trip_push(o0, out@, 3 * off@[b], c0[b] as int, ka, kb, kc, seq_filter(rs.take(t as int), q), r);
                } else {
                    assert(cnt@[b] == c0[b]);
                    if b < bu as int {
                        assert(off@[b + 1] <= off@[bu as int]);
                    } else {
                        assert(off@[bu as int + 1] <= off@[b]);
                    }
                    lemma_trip_frame(o0, out@, 3 * off@[b], c0[b] as int, ka, kb, kc, seq_filter(rs.take(t as int), q), pos as int);
                }
            }
        }
        t = t + 1;
    }
    proof {
        assert(rs.take(n as int) =~= rs);
        assert forall|b: int| 0 <= b < nb implies trip_at(out@, 3 * off@[b], #[trigger] cnt@[b] as int, ka, kb, kc, seqs(b)) by {}
    }
    Some((out, off, cnt))
}

} // verus!
