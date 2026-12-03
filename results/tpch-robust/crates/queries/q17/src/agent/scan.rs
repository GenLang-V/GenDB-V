//! The lineitem scan: for each lineitem row whose part key is listed (`keys::inrow`), a hit record of its slot
//! (the index of its key), quantity and price, put into the bucket of its slot (`bkt(s) = s >> bsh`: slot ranges
//! of `2^bsh` slots). One `ScanTask` per row range (the boundaries of `common::ranges::plan_ranges`); each task
//! returns one record list per
//! bucket, the hits of its range with slots in that bucket in ascending row order (`buckets_ok`).
//!
//! A range is scanned in chunks of `CHUNK` rows:
//! - with filters (`ks.filtered`, few keys): phase A (`collect_candidates`) tests each row in the key set's first
//!   filter (one `bt`) and, for the rows that pass, the second filter; the rows passing both (`candp`) go to a
//!   chunk-sized candidate buffer. Phase B (`lookup_cands`) looks each candidate up in the hash table and appends
//!   the hits to their buckets. The phase A loop has no other work, so it runs close to the speed of streaming the
//!   part-key column; the chunk's keys are still in cache for phase B.
//! - dense keys (`ks.dense`): phase A (`collect_dense`) tests each row's bit in the key range's bitmap (exact), phase
//!   B as above (the slot from the range's table).
//! - without filters (many keys: the filters would pass most rows): every row is looked up (`lookup_rows`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::keys::*;
use crate::agent::common::ranges::*;
use crate::agent::common::selection::*;
use crate::agent::common::keyset::*;
use crate::agent::common::dense::*;
use crate::agent::common::bits::bit;

verus! {

/// Rows per chunk of a scan task (64 KiB of part keys).
pub const CHUNK: usize = 8192;

/// The lineitem columns the scan reads.
#[derive(Clone, Copy)]
pub struct LineCols {
    pub l_pkey: &'static [i64],
    pub l_qty: &'static [i128],
    pub l_price: &'static [i128],
    pub nl: usize,
}

pub open spec fn line_cols_ok(c: LineCols, sv: StoresView) -> bool {
    &&& c.l_pkey@ == l_pkey(sv) && c.l_qty@ == l_qty(sv) && c.l_price@ == l_price(sv)
    &&& c.nl == n_l(sv)
    &&& l_pkey(sv).len() == n_l(sv) && l_qty(sv).len() == n_l(sv) && l_price(sv).len() == n_l(sv)
}

/// A hit record: (slot, quantity coefficient, price coefficient).
pub type Rec = (usize, i64, i64);

/// The bucket of slot `s`.
pub open spec fn bkt(s: usize, bsh: u64) -> u64 { (s as u64) >> bsh }

/// Lineitem row `l`'s part key is listed in a slot of bucket `b`.
pub open spec fn inbkt(keys: Seq<i64>, bsh: u64, b: int, sv: StoresView) -> spec_fn(int) -> bool {
    |l: int| exists|s: int| 0 <= s < keys.len() && #[trigger] keys[s] == l_pkey(sv)[l] && bkt(s as usize, bsh) == b
}

/// Record `r` is row `l`: its slot holds the row's part key, and its quantity and price are the row's.
pub open spec fn rec_ok(r: Rec, l: int, keys: Seq<i64>, sv: StoresView) -> bool {
    &&& 0 <= l < n_l(sv)
    &&& r.0 < keys.len()
    &&& keys[r.0 as int] == l_pkey(sv)[l]
    &&& r.1 as int == l_qty(sv)[l] as int
    &&& r.2 as int == l_price(sv)[l] as int
}

/// The records `v` are the rows `rows`, each with a slot of bucket `b`.
pub open spec fn bucket_ok(v: Seq<Rec>, rows: Seq<int>, keys: Seq<i64>, bsh: u64, b: int, sv: StoresView) -> bool {
    &&& v.len() == rows.len()
    &&& forall|j: int| 0 <= j < v.len() ==> rec_ok(#[trigger] v[j], rows[j], keys, sv) && bkt(v[j].0, bsh) == b
}

/// The record lists of `nb` buckets for the rows `lo..hi`.
pub open spec fn buckets_ok(bs: Seq<Vec<Rec>>, nb: int, lo: int, hi: int, keys: Seq<i64>, bsh: u64, sv: StoresView) -> bool {
    &&& bs.len() == nb
    &&& forall|b: int| 0 <= b < nb ==> bucket_ok(#[trigger] bs[b]@, range_filter(lo, hi, inbkt(keys, bsh, b, sv)), keys, bsh, b, sv)
}

/// The keys are distinct and every slot's bucket is below `nb`.
pub open spec fn slots_ok(keys: Seq<i64>, nb: int, bsh: u64) -> bool {
    &&& bsh < 64
    &&& keys.len() <= usize::MAX
    &&& forall|s: int, t: int| 0 <= s < keys.len() && 0 <= t < keys.len() && #[trigger] keys[s] == #[trigger] keys[t] ==> s == t
    &&& forall|s: int| 0 <= s < keys.len() ==> #[trigger] bkt(s as usize, bsh) < nb
}

/// Row `l`'s part key passes both filters of the key set (`f1`, `f2`): the candidates of phase A.
pub open spec fn candp(f1: Seq<u64>, f2: Seq<u64>, fb: u64, sv: StoresView) -> spec_fn(int) -> bool {
    |l: int| may_have(f1, f2, fb, l_pkey(sv)[l])
}

/// A listed row of slot `s` is in bucket `bkt(s)` and in no other.
pub proof fn lemma_inbkt_slot(keys: Seq<i64>, nb: int, bsh: u64, sv: StoresView, l: int, s: int, b: int)
    requires slots_ok(keys, nb, bsh), 0 <= s < keys.len(), keys[s] == l_pkey(sv)[l],
    ensures (inbkt(keys, bsh, b, sv))(l) == (bkt(s as usize, bsh) == b),
{
    if (inbkt(keys, bsh, b, sv))(l) {
        let t = choose|t: int| 0 <= t < keys.len() && #[trigger] keys[t] == l_pkey(sv)[l] && bkt(t as usize, bsh) == b;
        assert(keys[t] == keys[s]);
    }
}

/// A row whose part key is not listed is in no bucket.
pub proof fn lemma_inbkt_none(keys: Seq<i64>, bsh: u64, sv: StoresView, l: int, b: int)
    requires !contains_key(keys, l_pkey(sv)[l]),
    ensures !(inbkt(keys, bsh, b, sv))(l),
{
    if (inbkt(keys, bsh, b, sv))(l) {
        let t = choose|t: int| 0 <= t < keys.len() && #[trigger] keys[t] == l_pkey(sv)[l] && bkt(t as usize, bsh) == b;
    }
}

/// `nb` empty record lists.
fn empty_buckets(nb: usize) -> (bs: Vec<Vec<Rec>>)
    ensures bs@.len() == nb, forall|b: int| 0 <= b < nb ==> (#[trigger] bs@[b])@.len() == 0,
{
    let mut bs: Vec<Vec<Rec>> = Vec::with_capacity(nb);
    let mut b: usize = 0;
    while b < nb
        invariant b <= nb, bs@.len() == b, forall|u: int| 0 <= u < b ==> (#[trigger] bs@[u])@.len() == 0,
        decreases nb - b,
    {
        bs.push(Vec::new());
        b = b + 1;
    }
    bs
}

/// Phase A over rows `lo..hi`: the candidate rows, in ascending order, as `cand[0..nc]`. The filter words are
/// indexed through masks taken from the filters' own lengths (`2^fb - 1`, `2^(fb - 1) - 1`), which leave the word
/// unchanged (`lemma_word_masked`) and let the compiler drop the bounds checks of the probes.
#[inline(never)]
fn collect_candidates(c: &LineCols, ks: &KeySet, lo: usize, hi: usize, cand: &mut Vec<usize>, Ghost(sv): Ghost<StoresView>)
    -> (nc: usize)
    requires
        line_cols_ok(*c, sv), keyset_wf(ks), ks.filtered, lo < hi <= c.nl, old(cand)@.len() >= hi - lo,
    ensures
        final(cand)@.len() == old(cand)@.len(),
        nc == range_filter(lo as int, hi as int, candp(ks.f1@, ks.f2@, ks.fb, sv)).len(),
        forall|t: int| 0 <= t < nc ==> (#[trigger] final(cand)@[t]) as int
            == range_filter(lo as int, hi as int, candp(ks.f1@, ks.f2@, ks.fb, sv))[t],
{
    let ghost cp = candp(ks.f1@, ks.f2@, ks.fb, sv);
    let ghost cap = cand@.len();
    let ghost fb = ks.fb;
    proof {
        lemma_words(0, fb);
        assert((12u64 <= fb && fb <= 22u64) ==> (1u64 << sub(fb, 1u64)) >= 2048u64) by (bit_vector);
    }
    // the range as a slice of its own: the loop index is below the slice's length, so it has no bounds check
    let keys = vstd::slice::slice_subrange(c.l_pkey, lo, hi);
    let m = keys.len();
    let f1 = ks.f1.as_slice();
    let f2 = ks.f2.as_slice();
    let s1 = 64 - ks.fb;
    let m1 = (f1.len() - 1) as u64;
    let m2 = (f2.len() - 1) as u64;
    let mut nc: usize = 0;
    let mut j: usize = 0;
    while j < m
        invariant
            line_cols_ok(*c, sv), keyset_wf(ks), ks.filtered, keys@ == c.l_pkey@.subrange(lo as int, hi as int),
            m == hi - lo, f1@ == ks.f1@, f2@ == ks.f2@, fb == ks.fb, MIN_FILTER_BITS <= fb <= MAX_FILTER_BITS,
            s1 == sub(64u64, fb), m1 == sub(1u64 << fb, 1u64), m2 == sub(1u64 << sub(fb, 1u64), 1u64),
            f1@.len() == (1u64 << fb) as int, f2@.len() == (1u64 << sub(fb, 1u64)) as int,
            cp == candp(ks.f1@, ks.f2@, ks.fb, sv),
            j <= m, lo < hi <= c.nl, cand@.len() == cap, cap >= hi - lo,
            nc == range_filter(lo as int, lo + j, cp).len(), nc <= j,
            forall|t: int| 0 <= t < nc ==> (#[trigger] cand@[t]) as int == range_filter(lo as int, lo + j, cp)[t],
        decreases m - j,
    {
        let k = keys[j];
        let i = lo + j;
        assert(k == l_pkey(sv)[i as int]);
        let h = (k as u64).wrapping_mul(HMUL);
        proof {
            lemma_words(h, fb);
            lemma_word_masked(h, fb);
        }
        let w1 = ((h >> s1) & m1) as usize;
        let b1 = h & 63u64;
        let pass = if (f1[w1] >> b1) & 1u64 == 1u64 {
            let b2 = (h >> 6u64) & 63u64;
            let b3 = (h >> 12u64) & 63u64;
            assert(b2 < 64u64) by (bit_vector) requires b2 == (h >> 6u64) & 63u64;
            assert(b3 < 64u64) by (bit_vector) requires b3 == (h >> 12u64) & 63u64;
            let mk = (1u64 << b2) | (1u64 << b3);
            let w2 = ((h >> 20u64) & m2) as usize;
            f2[w2] & mk == mk
        } else {
            false
        };
        assert(pass == cp(i as int));
        if pass {
            let ghost c0 = cand@;
            cand[nc] = i;
            proof {
                assert forall|t: int| 0 <= t < nc + 1 implies (#[trigger] cand@[t]) as int
                    == range_filter(lo as int, i + 1, cp)[t] by {
                    if t < nc { assert(cand@[t] == c0[t]); }
                }
            }
            nc = nc + 1;
        }
        j = j + 1;
    }
    nc
}

/// The hit record of row `row` whose part key is in slot `s`.
/// Row `l`'s part key has its bit in the dense key set's bitmap: the candidates of dense phase A.
pub open spec fn dcandp(ks: &KeySet, sv: StoresView) -> spec_fn(int) -> bool {
    |l: int| dense_has(ks.pcs@, ks.kmin, ks.kmax, ks.ps, l_pkey(sv)[l])
}

/// Dense phase A over rows `lo..hi`: the rows whose key's bit is set, ascending, as `cand[0..nc]`.
#[inline(never)]
fn collect_dense(c: &LineCols, ks: &KeySet, lo: usize, hi: usize, cand: &mut Vec<usize>, Ghost(sv): Ghost<StoresView>)
    -> (nc: usize)
    requires
        line_cols_ok(*c, sv), keyset_wf(ks), ks.dense, lo < hi <= c.nl, old(cand)@.len() >= hi - lo,
    ensures
        final(cand)@.len() == old(cand)@.len(),
        nc == range_filter(lo as int, hi as int, dcandp(ks, sv)).len(),
        forall|t: int| 0 <= t < nc ==> (#[trigger] final(cand)@[t]) as int
            == range_filter(lo as int, hi as int, dcandp(ks, sv))[t],
{
    let ghost cp = dcandp(ks, sv);
    let ghost cap = cand@.len();
    let keys = vstd::slice::slice_subrange(c.l_pkey, lo, hi);
    let m = keys.len();
    let pcs = &ks.pcs;
    let kmin = ks.kmin;
    let kmax = ks.kmax;
    let ps = ks.ps;
    proof { lemma_ps(ps); }
    let pm: u64 = (1u64 << ps) - 1;
    let mut nc: usize = 0;
    let mut j: usize = 0;
    while j < m
        invariant
            line_cols_ok(*c, sv), keyset_wf(ks), ks.dense, keys@ == c.l_pkey@.subrange(lo as int, hi as int),
            m == hi - lo, pcs == &ks.pcs, kmin == ks.kmin, kmax == ks.kmax, ps == ks.ps, pm == sub(1u64 << ps, 1u64),
            cp == dcandp(ks, sv),
            j <= m, lo < hi <= c.nl, cand@.len() == cap, cap >= hi - lo,
            nc == range_filter(lo as int, lo + j, cp).len(), nc <= j,
            forall|t: int| 0 <= t < nc ==> (#[trigger] cand@[t]) as int == range_filter(lo as int, lo + j, cp)[t],
        decreases m - j,
    {
        let k = keys[j];
        let i = lo + j;
        assert(k == l_pkey(sv)[i as int]);
        let pass = if k >= kmin && k <= kmax {
            let d = (k - kmin) as u64;
            proof { lemma_pos(d, doff(kmax, kmin), ps); lemma_ps(ps); }
            let p = (d >> ps) as usize;
            let l = d & pm;
            proof { assert(piece_ok(ks.keys@, kmin, kmax, ps, p as int, ks.pcs@[p as int])); }
            let wi = (l >> 6) as usize;
            let pc = &ks.pcs[p];
            assert(*pc == ks.pcs@[p as int]);
            let w = pc.bits[wi];
            assert(w == ks.pcs@[p as int].bits@[wi as int]);
            assert(d == doff(k, kmin) && p as u64 == dpart(d, ps) && l == dloc(d, ps));
            assert(dpart(doff(k, kmin), ps) < ks.pcs@.len());
            let ghost gp: int = dpart(doff(k, kmin), ps) as int;
            let ghost gw: int = (dloc(doff(k, kmin), ps) >> 6u64) as int;
            assert(gp == p as int);
            assert((l >> 6u64) == (dloc(doff(k, kmin), ps) >> 6u64));
            assert(gw == wi as int);
            assert(w == ks.pcs@[gp].bits@[gw]);
            let r = (w >> (l & 63)) & 1u64 == 1u64;
            assert(r == bit(w, l & 63u64));
            assert(r == dense_has(ks.pcs@, ks.kmin, ks.kmax, ks.ps, k));
            r
        } else {
            false
        };
        assert(pass == cp(i as int));
        if pass {
            let ghost c0 = cand@;
            cand.set(nc, i);
            proof {
                assert forall|t: int| 0 <= t < nc + 1 implies (#[trigger] cand@[t]) as int
                    == range_filter(lo as int, i + 1, cp)[t] by {
                    if t < nc { assert(cand@[t] == c0[t]); }
                }
            }
            nc = nc + 1;
        }
        j = j + 1;
    }
    nc
}

#[inline(always)]
fn hit_rec(c: &LineCols, row: usize, s: usize, Ghost(keys): Ghost<Seq<i64>>, Ghost(sv): Ghost<StoresView>) -> (r: Rec)
    requires line_cols_ok(*c, sv), domains_ok(sv), row < c.nl, s < keys.len(), keys[s as int] == l_pkey(sv)[row as int],
    ensures rec_ok(r, row as int, keys, sv), r.0 == s,
    no_unwind
{
    proof {
        assert(num15(l_qty(sv)[row as int]));
        assert(num15(l_price(sv)[row as int]));
    }
    (s, c.l_qty[row] as i64, c.l_price[row] as i64)
}

/// Append row `row` (the next row after the rows `prev` of every bucket) to the buckets: to its slot's bucket when
/// its key is listed.
#[inline(always)]
fn add_found(c: &LineCols, ks: &KeySet, row: usize, found: Option<usize>, bs: &mut Vec<Vec<Rec>>, nb: usize, bsh: u64,
    Ghost(prev): Ghost<spec_fn(int) -> Seq<int>>, Ghost(sv): Ghost<StoresView>)
    requires
        line_cols_ok(*c, sv), keyset_wf(ks), domains_ok(sv), row < c.nl, slots_ok(ks.keys@, nb as int, bsh),
        found matches Some(s) ==> s < ks.n && ks.keys@[s as int] == l_pkey(sv)[row as int],
        found is None ==> !contains_key(ks.keys@, l_pkey(sv)[row as int]),
        old(bs)@.len() == nb,
        forall|b: int| 0 <= b < nb ==> bucket_ok(#[trigger] old(bs)@[b]@, prev(b), ks.keys@, bsh, b, sv),
    ensures
        final(bs)@.len() == nb,
        forall|b: int| 0 <= b < nb ==> bucket_ok(#[trigger] final(bs)@[b]@,
            if (inbkt(ks.keys@, bsh, b, sv))(row as int) { prev(b).push(row as int) } else { prev(b) }, ks.keys@, bsh, b, sv),
{
    let ghost keys = ks.keys@;
    match found {
        Some(s) => {
            let r = hit_rec(c, row, s, Ghost(keys), Ghost(sv));
            let b0 = ((s as u64) >> bsh) as usize;
            assert(bkt((s as int) as usize, bsh) < nb);
            let ghost bs0 = bs@;
            let ghost v0 = bs@[b0 as int]@;
            bs[b0].push(r);
            proof {
                assert forall|b: int| 0 <= b < nb implies bucket_ok(#[trigger] bs@[b]@,
                    if (inbkt(keys, bsh, b, sv))(row as int) { prev(b).push(row as int) } else { prev(b) }, keys, bsh, b, sv) by {
                    lemma_inbkt_slot(keys, nb as int, bsh, sv, row as int, s as int, b);
                    if b == b0 as int {
                        let v1 = bs@[b]@;
                        assert(v1 == v0.push(r));
                        let rows1 = prev(b).push(row as int);
                        assert forall|j: int| 0 <= j < v1.len() implies rec_ok(#[trigger] v1[j], rows1[j], keys, sv) && bkt(v1[j].0, bsh) == b by {
                            if j < v0.len() { assert(v1[j] == v0[j]); }
                        }
                    } else {
                        assert(bs@[b] == bs0[b]);
                    }
                }
            }
        },
        None => {
            proof {
                assert forall|b: int| 0 <= b < nb implies !(#[trigger] inbkt(keys, bsh, b, sv))(row as int) by {
                    lemma_inbkt_none(keys, bsh, sv, row as int, b);
                }
            }
        },
    }
}

/// Append row `row` to the buckets, looking its key up.
#[inline(always)]
fn add_row(c: &LineCols, ks: &KeySet, row: usize, bs: &mut Vec<Vec<Rec>>, nb: usize, bsh: u64,
    Ghost(prev): Ghost<spec_fn(int) -> Seq<int>>, Ghost(sv): Ghost<StoresView>)
    requires
        line_cols_ok(*c, sv), keyset_wf(ks), domains_ok(sv), row < c.nl, slots_ok(ks.keys@, nb as int, bsh),
        old(bs)@.len() == nb,
        forall|b: int| 0 <= b < nb ==> bucket_ok(#[trigger] old(bs)@[b]@, prev(b), ks.keys@, bsh, b, sv),
    ensures
        final(bs)@.len() == nb,
        forall|b: int| 0 <= b < nb ==> bucket_ok(#[trigger] final(bs)@[b]@,
            if (inbkt(ks.keys@, bsh, b, sv))(row as int) { prev(b).push(row as int) } else { prev(b) }, ks.keys@, bsh, b, sv),
{
    let found = find_slot(ks, c.l_pkey[row]);
    add_found(c, ks, row, found, bs, nb, bsh, Ghost(prev), Ghost(sv));
}

/// The lookups of the candidates `cand[0..nc]` (the rows `cands`), into `sl[0..nc]`: the slot, or `ks.n` when the key
/// is not in the set. Done before any record is read, so that the quantity and price reads of the hits (random
/// rows) do not wait behind the hash probes and overlap each other.
fn find_cands(c: &LineCols, ks: &KeySet, cand: &Vec<usize>, nc: usize, sl: &mut Vec<usize>,
    Ghost(cands): Ghost<Seq<int>>, Ghost(sv): Ghost<StoresView>)
    requires
        line_cols_ok(*c, sv), keyset_wf(ks), nc == cands.len(), nc <= cand@.len(), nc <= old(sl)@.len(),
        forall|t: int| 0 <= t < nc ==> 0 <= #[trigger] cands[t] < c.nl && cand@[t] as int == cands[t],
    ensures
        final(sl)@.len() == old(sl)@.len(),
        forall|t: int| 0 <= t < nc ==> slot_ok(#[trigger] final(sl)@[t], ks, l_pkey(sv)[cands[t]]),
{
    let n = ks.n;
    let mut j: usize = 0;
    while j < nc
        invariant
            line_cols_ok(*c, sv), keyset_wf(ks), n == ks.n, nc == cands.len(), nc <= cand@.len(), nc <= sl@.len(),
            sl@.len() == old(sl)@.len(), j <= nc,
            forall|t: int| 0 <= t < nc ==> 0 <= #[trigger] cands[t] < c.nl && cand@[t] as int == cands[t],
            forall|t: int| 0 <= t < j ==> slot_ok(#[trigger] sl@[t], ks, l_pkey(sv)[cands[t]]),
        decreases nc - j,
    {
        let row = cand[j];
        assert(row as int == cands[j as int]);
        let v = match find_slot(ks, c.l_pkey[row]) { Some(s) => s, None => n };
        let ghost sl0 = sl@;
        sl.set(j, v);
        proof {
            assert forall|t: int| 0 <= t < j + 1 implies slot_ok(#[trigger] sl@[t], ks, l_pkey(sv)[cands[t]]) by {
                if t < j { assert(sl@[t] == sl0[t]); }
            }
        }
        j = j + 1;
    }
}

/// `v` is the slot of key `k` (`v < n`), or `n` when `k` is not in the set.
pub open spec fn slot_ok(v: usize, ks: &KeySet, k: i64) -> bool {
    &&& v < ks.n ==> ks.keys@[v as int] == k
    &&& v >= ks.n ==> v == ks.n && !contains_key(ks.keys@, k)
}

/// Phase B: the candidate rows `cand[0..nc]` (the rows `cands`) looked up and appended to the buckets.
fn lookup_cands(c: &LineCols, ks: &KeySet, cand: &Vec<usize>, nc: usize, sl: &mut Vec<usize>, bs: &mut Vec<Vec<Rec>>,
    nb: usize, bsh: u64, Ghost(base): Ghost<spec_fn(int) -> Seq<int>>, Ghost(cands): Ghost<Seq<int>>, Ghost(sv): Ghost<StoresView>)
    requires
        line_cols_ok(*c, sv), keyset_wf(ks), domains_ok(sv), slots_ok(ks.keys@, nb as int, bsh),
        nc == cands.len(), nc <= cand@.len(), nc <= old(sl)@.len(),
        forall|t: int| 0 <= t < nc ==> 0 <= #[trigger] cands[t] < c.nl && cand@[t] as int == cands[t],
        old(bs)@.len() == nb,
        forall|b: int| 0 <= b < nb ==> bucket_ok(#[trigger] old(bs)@[b]@, base(b), ks.keys@, bsh, b, sv),
    ensures
        final(sl)@.len() == old(sl)@.len(),
        final(bs)@.len() == nb,
        forall|b: int| 0 <= b < nb ==> bucket_ok(#[trigger] final(bs)@[b]@, base(b) + seq_filter(cands, inbkt(ks.keys@, bsh, b, sv)),
            ks.keys@, bsh, b, sv),
{
    let ghost keys = ks.keys@;
    find_cands(c, ks, cand, nc, sl, Ghost(cands), Ghost(sv));
    let n = ks.n;
    let mut j: usize = 0;
    proof {
        assert forall|b: int| 0 <= b < nb implies bucket_ok(#[trigger] bs@[b]@, base(b) + seq_filter(cands.take(0), inbkt(keys, bsh, b, sv)),
            keys, bsh, b, sv) by {
            assert(seq_filter(cands.take(0), inbkt(keys, bsh, b, sv)) =~= Seq::<int>::empty());
            assert(base(b) + Seq::<int>::empty() =~= base(b));
        }
    }
    while j < nc
        invariant
            line_cols_ok(*c, sv), keyset_wf(ks), domains_ok(sv), slots_ok(keys, nb as int, bsh), keys == ks.keys@,
            nc == cands.len(), nc <= cand@.len(), j <= nc, n == ks.n, nc <= sl@.len(),
            forall|t: int| 0 <= t < nc ==> 0 <= #[trigger] cands[t] < c.nl && cand@[t] as int == cands[t],
            forall|t: int| 0 <= t < nc ==> slot_ok(#[trigger] sl@[t], ks, l_pkey(sv)[cands[t]]),
            bs@.len() == nb,
            forall|b: int| 0 <= b < nb ==> bucket_ok(#[trigger] bs@[b]@, base(b) + seq_filter(cands.take(j as int), inbkt(keys, bsh, b, sv)),
                keys, bsh, b, sv),
        decreases nc - j,
    {
        let row = cand[j];
        assert(row as int == cands[j as int]);
        let v = sl[j];
        assert(slot_ok(sl@[j as int], ks, l_pkey(sv)[cands[j as int]]));
        let found = if v < n { Some(v) } else { None };
        let ghost prev = |b: int| base(b) + seq_filter(cands.take(j as int), inbkt(keys, bsh, b, sv));
        add_found(c, ks, row, found, bs, nb, bsh, Ghost(prev), Ghost(sv));
        proof {
            lemma_take_step(cands, j as int);
            assert forall|b: int| 0 <= b < nb implies bucket_ok(#[trigger] bs@[b]@,
                base(b) + seq_filter(cands.take(j + 1), inbkt(keys, bsh, b, sv)), keys, bsh, b, sv) by {
                let p = inbkt(keys, bsh, b, sv);
                lemma_seq_filter_push(cands.take(j as int), row as int, p);
                if p(row as int) {
                    assert(base(b) + seq_filter(cands.take(j as int), p).push(row as int)
                        =~= (base(b) + seq_filter(cands.take(j as int), p)).push(row as int));
                }
            }
        }
        j = j + 1;
    }
    proof { assert(cands.take(nc as int) =~= cands); }
}

/// Without filters: every row of `lo..hi` looked up and appended to the buckets.
fn lookup_rows(c: &LineCols, ks: &KeySet, lo: usize, hi: usize, bs: &mut Vec<Vec<Rec>>, nb: usize, bsh: u64,
    Ghost(base): Ghost<spec_fn(int) -> Seq<int>>, Ghost(sv): Ghost<StoresView>)
    requires
        line_cols_ok(*c, sv), keyset_wf(ks), domains_ok(sv), slots_ok(ks.keys@, nb as int, bsh), lo <= hi <= c.nl,
        old(bs)@.len() == nb,
        forall|b: int| 0 <= b < nb ==> bucket_ok(#[trigger] old(bs)@[b]@, base(b), ks.keys@, bsh, b, sv),
    ensures
        final(bs)@.len() == nb,
        forall|b: int| 0 <= b < nb ==> bucket_ok(#[trigger] final(bs)@[b]@,
            base(b) + range_filter(lo as int, hi as int, inbkt(ks.keys@, bsh, b, sv)), ks.keys@, bsh, b, sv),
{
    let ghost keys = ks.keys@;
    let mut i = lo;
    proof {
        assert forall|b: int| 0 <= b < nb implies bucket_ok(#[trigger] bs@[b]@,
            base(b) + range_filter(lo as int, lo as int, inbkt(keys, bsh, b, sv)), keys, bsh, b, sv) by {
            assert(base(b) + range_filter(lo as int, lo as int, inbkt(keys, bsh, b, sv)) =~= base(b));
        }
    }
    while i < hi
        invariant
            line_cols_ok(*c, sv), keyset_wf(ks), domains_ok(sv), slots_ok(keys, nb as int, bsh), keys == ks.keys@,
            lo <= i <= hi, hi <= c.nl, bs@.len() == nb,
            forall|b: int| 0 <= b < nb ==> bucket_ok(#[trigger] bs@[b]@,
                base(b) + range_filter(lo as int, i as int, inbkt(keys, bsh, b, sv)), keys, bsh, b, sv),
        decreases hi - i,
    {
        let ghost prev = |b: int| base(b) + range_filter(lo as int, i as int, inbkt(keys, bsh, b, sv));
        add_row(c, ks, i, bs, nb, bsh, Ghost(prev), Ghost(sv));
        proof {
            assert forall|b: int| 0 <= b < nb implies bucket_ok(#[trigger] bs@[b]@,
                base(b) + range_filter(lo as int, i + 1, inbkt(keys, bsh, b, sv)), keys, bsh, b, sv) by {
                let p = inbkt(keys, bsh, b, sv);
                if p(i as int) {
                    assert(base(b) + range_filter(lo as int, i as int, p).push(i as int)
                        =~= (base(b) + range_filter(lo as int, i as int, p)).push(i as int));
                }
            }
        }
        i = i + 1;
    }
}

/// Scan rows `lo..hi` into `nb` buckets.
pub fn scan_range(c: &LineCols, ks: &KeySet, lo: usize, hi: usize, nb: usize, bsh: u64,
    Ghost(sv): Ghost<StoresView>) -> (bs: Vec<Vec<Rec>>)
    requires
        line_cols_ok(*c, sv), keyset_wf(ks), domains_ok(sv), slots_ok(ks.keys@, nb as int, bsh), lo <= hi <= c.nl,
    ensures
        buckets_ok(bs@, nb as int, lo as int, hi as int, ks.keys@, bsh, sv),
{
    let ghost keys = ks.keys@;
    let ghost cp = candp(ks.f1@, ks.f2@, ks.fb, sv);
    let mut bs = empty_buckets(nb);
    let filtered = ks.filtered;
    let staged = filtered || ks.dense;
    let mut cand: Vec<usize> = if staged { vec![0usize; CHUNK] } else { Vec::new() };
    let mut sl: Vec<usize> = if staged { vec![0usize; CHUNK] } else { Vec::new() };
    let mut i = lo;
    proof {
        assert forall|b: int| 0 <= b < nb implies bucket_ok(#[trigger] bs@[b]@,
            range_filter(lo as int, lo as int, inbkt(keys, bsh, b, sv)), keys, bsh, b, sv) by {}
    }
    while i < hi
        invariant
            line_cols_ok(*c, sv), keyset_wf(ks), domains_ok(sv), slots_ok(keys, nb as int, bsh), keys == ks.keys@,
            cp == candp(ks.f1@, ks.f2@, ks.fb, sv),
            lo <= i <= hi, hi <= c.nl, bs@.len() == nb, filtered == ks.filtered, staged == (filtered || ks.dense),
            staged ==> cand@.len() == CHUNK, staged ==> sl@.len() == CHUNK,
            forall|b: int| 0 <= b < nb ==> bucket_ok(#[trigger] bs@[b]@,
                range_filter(lo as int, i as int, inbkt(keys, bsh, b, sv)), keys, bsh, b, sv),
        decreases hi - i,
    {
        let e = if hi - i > CHUNK { i + CHUNK } else { hi };
        let ghost base = |b: int| range_filter(lo as int, i as int, inbkt(keys, bsh, b, sv));
        if ks.dense {
            let nc = collect_dense(c, ks, i, e, &mut cand, Ghost(sv));
            let ghost dp = dcandp(ks, sv);
            let ghost cands = range_filter(i as int, e as int, dp);
            proof { lemma_range_filter_members(i as int, e as int, dp); }
            lookup_cands(c, ks, &cand, nc, &mut sl, &mut bs, nb, bsh, Ghost(base), Ghost(cands), Ghost(sv));
            proof {
                assert forall|b: int| 0 <= b < nb implies bucket_ok(#[trigger] bs@[b]@,
                    range_filter(lo as int, e as int, inbkt(keys, bsh, b, sv)), keys, bsh, b, sv) by {
                    let p = inbkt(keys, bsh, b, sv);
                    lemma_filter_range_filter(i as int, e as int, dp, p);
                    assert forall|l: int| i <= l < e implies #[trigger] and_pred(dp, p)(l) == p(l) by {
                        if p(l) {
                            let s = choose|s: int| 0 <= s < keys.len() && #[trigger] keys[s] == l_pkey(sv)[l] && bkt(s as usize, bsh) == b;
                            lemma_dense_has(keys, ks.kmin, ks.kmax, ks.ps, ks.pcs@, s);
                        }
                    }
                    lemma_range_filter_ext(i as int, e as int, and_pred(dp, p), p);
                    lemma_range_filter_concat(lo as int, i as int, e as int, p);
                }
            }
        } else if filtered {
            let nc = collect_candidates(c, ks, i, e, &mut cand, Ghost(sv));
            let ghost cands = range_filter(i as int, e as int, cp);
            proof { lemma_range_filter_members(i as int, e as int, cp); }
            lookup_cands(c, ks, &cand, nc, &mut sl, &mut bs, nb, bsh, Ghost(base), Ghost(cands), Ghost(sv));
            proof {
                assert forall|b: int| 0 <= b < nb implies bucket_ok(#[trigger] bs@[b]@,
                    range_filter(lo as int, e as int, inbkt(keys, bsh, b, sv)), keys, bsh, b, sv) by {
                    let p = inbkt(keys, bsh, b, sv);
                    // the listed rows are candidates: a listed key passes both filters
                    lemma_filter_range_filter(i as int, e as int, cp, p);
                    assert forall|l: int| i <= l < e implies #[trigger] and_pred(cp, p)(l) == p(l) by {
                        if p(l) {
                            let s = choose|s: int| 0 <= s < keys.len() && #[trigger] keys[s] == l_pkey(sv)[l] && bkt(s as usize, bsh) == b;
                            assert(may_have(ks.f1@, ks.f2@, ks.fb, keys[s]));
                        }
                    }
                    lemma_range_filter_ext(i as int, e as int, and_pred(cp, p), p);
                    lemma_range_filter_concat(lo as int, i as int, e as int, p);
                }
            }
        } else {
            lookup_rows(c, ks, i, e, &mut bs, nb, bsh, Ghost(base), Ghost(sv));
            proof {
                assert forall|b: int| 0 <= b < nb implies bucket_ok(#[trigger] bs@[b]@,
                    range_filter(lo as int, e as int, inbkt(keys, bsh, b, sv)), keys, bsh, b, sv) by {
                    lemma_range_filter_concat(lo as int, i as int, e as int, inbkt(keys, bsh, b, sv));
                }
            }
        }
        i = e;
    }
    bs
}

/// One task: the rows `lo..hi`.
pub struct ScanTask {
    pub cols: LineCols,
    pub ks: Arc<KeySet>,
    pub lo: usize,
    pub hi: usize,
    pub nb: usize,
    pub bsh: u64,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for ScanTask {
    type Output = Vec<Vec<Rec>>;

    open spec fn pre(&self) -> bool {
        &&& line_cols_ok(self.cols, self.sv@)
        &&& keyset_wf(&*self.ks)
        &&& domains_ok(self.sv@)
        &&& slots_ok(self.ks.keys@, self.nb as int, self.bsh)
        &&& self.lo <= self.hi <= self.cols.nl
    }

    open spec fn post(&self, out: Vec<Vec<Rec>>) -> bool {
        buckets_ok(out@, self.nb as int, self.lo as int, self.hi as int, self.ks.keys@, self.bsh, self.sv@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<Vec<Rec>>) {
        let c = self.cols;
        scan_range(&c, &*self.ks, self.lo, self.hi, self.nb, self.bsh, self.sv)
    }
}

/// The buckets of every range: `outs[t]` holds the buckets of the rows `bnd[t]..bnd[t + 1]`.
pub open spec fn scan_ok(outs: Seq<Vec<Vec<Rec>>>, bnd: Seq<usize>, nb: int, keys: Seq<i64>, bsh: u64, sv: StoresView) -> bool {
    &&& outs.len() == bnd.len() - 1
    &&& forall|t: int| 0 <= t < outs.len() ==> buckets_ok(#[trigger] outs[t]@, nb, bnd[t] as int, bnd[t + 1] as int, keys, bsh, sv)
}

/// The scan of all lineitem rows in one task per range of `bnd`.
pub fn scan_pass(c: LineCols, ks: Arc<KeySet>, bnd: &Vec<usize>, nb: usize, bsh: u64, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>) -> (r: Result<Vec<Vec<Vec<Rec>>>, WorkerFailure>)
    requires line_cols_ok(c, sv), keyset_wf(&*ks), domains_ok(sv), slots_ok(ks.keys@, nb as int, bsh), bnd_ok(bnd@, c.nl as int),
    ensures r matches Ok(outs) ==> scan_ok(outs@, bnd@, nb as int, ks.keys@, bsh, sv),
{
    let nt = bnd.len() - 1;
    let mut tasks: Vec<ScanTask> = Vec::new();
    let mut k: usize = 0;
    while k < nt
        invariant
            line_cols_ok(c, sv), keyset_wf(&*ks), domains_ok(sv), slots_ok(ks.keys@, nb as int, bsh), bnd_ok(bnd@, c.nl as int),
            nt == bnd@.len() - 1, k <= nt,
            tasks@.len() == k,
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre()
                && tasks@[t].sv@ == sv && tasks@[t].ks == ks && tasks@[t].nb == nb && tasks@[t].bsh == bsh
                && tasks@[t].lo == bnd@[t] && tasks@[t].hi == bnd@[t + 1],
        decreases nt - k,
    {
        let lo = bnd[k];
        let hi = bnd[k + 1];
        assert(lo <= hi <= c.nl);
        let task = ScanTask { cols: c, ks: ks.clone(), lo, hi, nb, bsh, sv: Ghost(sv) };
        tasks.push(task);
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|t: int| 0 <= t < outs@.len() implies buckets_ok(#[trigger] outs@[t]@, nb as int, bnd@[t] as int,
            bnd@[t + 1] as int, ks.keys@, bsh, sv) by {
            assert(tasks0[t].post(outs@[t]));
        }
    }
    Ok(outs)
}

} // verus!
