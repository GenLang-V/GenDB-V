//! The partsupp pass: the partsupp rows whose part key is a matching part's (`qrows`), each written as the triple
//! (part key, supplier key, availability) into a flat list (`ps_collect`), which the scan task then splits into
//! part-key buckets (`common::buckets::partition`).
//!
//! Kernel, per block of 64 rows: a mask of the rows whose part key passes the coarse filter (`ps_block_mask`, the
//! part-key column read in order, no branch on the outcome), then only for the mask's rows, lowest first, the exact
//! supplier-key test and the exact part-key test. A row whose key fails the coarse filter is not a matching part's.
use vstd::prelude::*;
use crate::agent::common::bitset::*;
use crate::agent::common::tz::tz64;
use crate::agent::linepass::lemma_range_filter_skip;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::agent::tables::*;
use crate::agent::normal::*;
use crate::agent::keys::*;
use crate::agent::common::selection::*;
use crate::agent::common::buckets::*;
use crate::agent::bucket::*;

verus! {

/// Partsupp row `q`'s part matches and its supplier is one of a nation named `$3` (`fsup`).
pub open spec fn inp(sv: StoresView, ps: Seq<Literal>) -> spec_fn(int) -> bool {
    |q: int| in_part(sv, ps, pspk(sv)[q] as int) && fsup(sv, ps, pssk(sv)[q] as int)
}

/// The partsupp rows of `[lo, hi)` whose part matches, ascending.
pub open spec fn qrows(sv: StoresView, ps: Seq<Literal>, lo: int, hi: int) -> Seq<int> { range_filter(lo, hi, inp(sv, ps)) }

/// `out[0 .. 3 n]` holds the key pairs and availabilities of the partsupp rows `qs`, one triple per row.
pub open spec fn ps_out_ok(out: Seq<i64>, n: int, sv: StoresView, qs: Seq<int>) -> bool {
    &&& n == qs.len() && 3 * n <= out.len()
    &&& forall|t: int| 0 <= t < n ==> out[3 * t] == pspk(sv)[#[trigger] qs[t]] && out[3 * t + 1] == pssk(sv)[qs[t]]
            && out[3 * t + 2] == psaq(sv)[qs[t]]
}

/// The key set of the part pass decides `in_part`.
pub open spec fn keys_decide(keys: Seq<int>, sv: StoresView, ps: Seq<Literal>) -> bool {
    forall|v: int| #[trigger] keys.contains(v) == in_part(sv, ps, v)
}

/// Every part key of lineitem and partsupp is one of `keys` (the pattern matches every part name; the foreign keys
/// lineitem -> partsupp -> part).
pub open spec fn kall_ok(keys: Seq<int>, sv: StoresView) -> bool {
    &&& forall|l: int| 0 <= l < n_l(sv) ==> #[trigger] keys.contains(lpk(sv)[l] as int)
    &&& forall|q: int| 0 <= q < n_ps(sv) ==> #[trigger] keys.contains(pspk(sv)[q] as int)
}

/// The part-key set of a scan: the bitmap `kb` of `keys`, or (`kall`) every key is one of `keys` and `kb` is unused.
pub open spec fn kset_ok(kb: KeyBits, keys: Seq<int>, kall: bool, sv: StoresView) -> bool {
    &&& kb_wf(kb)
    &&& kall ==> kall_ok(keys, sv)
    &&& !kall ==> kb_ok(kb, keys)
}

/// The partsupp columns a partsupp range is scanned with.
pub open spec fn ps_cols_ok(pspk: &[i64], pssk: &[i64], psaq: &[i64], nps: usize, sv: StoresView) -> bool {
    &&& pspk@ == crate::agent::tables::pspk(sv) && pssk@ == crate::agent::tables::pssk(sv) && psaq@ == crate::agent::tables::psaq(sv)
    &&& nps as int == n_ps(sv) && pssk@.len() == n_ps(sv) && psaq@.len() == n_ps(sv)
}

/// Partsupp row `q` is a candidate of the coarse filter: every row (`kall`), else the rows whose part key passes it.
pub open spec fn pcand(sv: StoresView, kb: KeyBits, kall: bool, q: int) -> bool {
    kall || coarse_hit(kb, pspk(sv)[q] as int)
}

/// One more row of a candidate mask: `m` holds the candidate bits of rows `q .. q + t`; the result also the bit of
/// row `q + t` (part key `v`), set without a branch.
#[inline(always)]
fn pmask_step(m: u64, v: i64, t: usize, q: usize, kb: &KeyBits, kall: bool, Ghost(sv): Ghost<StoresView>) -> (r: u64)
    requires
        t < 64, q + t < crate::agent::tables::pspk(sv).len(), v == crate::agent::tables::pspk(sv)[q + t], kb_wf(*kb),
        forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == ((u as int) < t && pcand(sv, *kb, kall, q + u)),
    ensures
        forall|u: u64| u < 64 ==> #[trigger] bit(r, u) == ((u as int) < t + 1 && pcand(sv, *kb, kall, q + u)),
{
    let keep = kall || kb_coarse(kb, v);
    let c = keep as u64;
    proof { assert(keep == pcand(sv, *kb, kall, q + t)); }
    let tt = t as u64;
    let b = c << tt;
    let r = m | b;
    proof {
        assert forall|u: u64| u < 64 implies #[trigger] bit(r, u) == ((u as int) < t + 1 && pcand(sv, *kb, kall, q + u)) by {
            if keep {
                assert(c == 1u64);
                assert(b == 1u64 << tt);
                lemma_bit_or(m, tt, u);
            } else {
                assert(c == 0u64);
                assert(b == 0u64) by (bit_vector) requires b == (0u64 << tt), tt < 64;
                assert(r == m) by (bit_vector) requires r == m | b, b == 0u64;
            }
        }
    }
    r
}

/// The candidate mask of rows `q .. bend` (at most 64): bit `u` is set exactly for a candidate row `q + u`; a whole
/// block takes a loop with a constant bound.
#[inline(always)]
fn ps_block_mask(pspk: &[i64], nps: usize, kb: &KeyBits, kall: bool, q: usize, bend: usize, Ghost(sv): Ghost<StoresView>) -> (m: u64)
    requires pspk@ == crate::agent::tables::pspk(sv), pspk@.len() == nps, q <= bend <= nps, bend - q <= 64, kb_wf(*kb),
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == ((u as int) < bend - q && pcand(sv, *kb, kall, q + u)),
{
    let blk = &pspk[q..bend];
    let n = bend - q;
    let mut m: u64 = 0;
    let mut t: usize = 0;
    proof {
        assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == ((u as int) < t && pcand(sv, *kb, kall, q + u)) by {
            lemma_bit_zero(u);
        }
    }
    if n == 64 {
        while t < 64
            invariant
                pspk@ == crate::agent::tables::pspk(sv), pspk@.len() == nps, q <= bend <= nps, n == bend - q, n == 64, t <= 64,
                blk@ == pspk@.subrange(q as int, bend as int), kb_wf(*kb),
                forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == ((u as int) < t && pcand(sv, *kb, kall, q + u)),
            decreases 64 - t,
        {
            m = pmask_step(m, blk[t], t, q, kb, kall, Ghost(sv));
            t = t + 1;
        }
    } else {
        while t < n
            invariant
                pspk@ == crate::agent::tables::pspk(sv), pspk@.len() == nps, q <= bend <= nps, n == bend - q, n <= 64, t <= n,
                blk@ == pspk@.subrange(q as int, bend as int), kb_wf(*kb),
                forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == ((u as int) < t && pcand(sv, *kb, kall, q + u)),
            decreases n - t,
        {
            m = pmask_step(m, blk[t], t, q, kb, kall, Ghost(sv));
            t = t + 1;
        }
    }
    m
}

/// `ps_collect` for one mode (inlined with a constant `kall`): (part key, supplier key, availability).
#[inline(always)]
fn ps_collect_k(pspk: &[i64], pssk: &[i64], psaq: &[i64], nps: usize, kb: &KeyBits, kall: bool, pfirst: bool, fkb: &KeyBits, lo: usize, hi: usize,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(keys): Ghost<Seq<int>>, Ghost(fks): Ghost<Seq<int>>)
    -> (r: (Vec<i64>, usize))
    requires
        ps_cols_ok(pspk, pssk, psaq, nps, sv), kset_ok(*kb, keys, kall, sv), keys_decide(keys, sv, ps), kb_ok(*fkb, fks),
        fkeys_decide(fks, sv, ps), lo <= hi <= nps, pfirst ==> !kall,
    ensures
        trip_at(r.0@, 0, r.1 as int, crate::agent::tables::pspk(sv), crate::agent::tables::pssk(sv), ps_c(sv), qrows(sv, ps, lo as int, hi as int)),
        r.0@.len() == 3 * r.1,
{
    let ghost (ka, kb2, kc) = (crate::agent::tables::pspk(sv), crate::agent::tables::pssk(sv), ps_c(sv));
    let ghost f = inp(sv, ps);
    let mut flat: Vec<i64> = Vec::new();
    let mut n: usize = 0;
    let mut q = lo;
    proof { assert(qrows(sv, ps, lo as int, lo as int) =~= Seq::<int>::empty()); }
    while q < hi
        invariant
            ps_cols_ok(pspk, pssk, psaq, nps, sv), kset_ok(*kb, keys, kall, sv), keys_decide(keys, sv, ps), kb_ok(*fkb, fks),
            fkeys_decide(fks, sv, ps), lo <= q <= hi <= nps, n <= q - lo, flat@.len() == 3 * n, f == inp(sv, ps), pfirst ==> !kall,
            ka == crate::agent::tables::pspk(sv), kb2 == crate::agent::tables::pssk(sv), kc == ps_c(sv),
            trip_at(flat@, 0, n as int, ka, kb2, kc, qrows(sv, ps, lo as int, q as int)),
        decreases hi - q,
    {
        let bend = if hi - q >= 64 { q + 64 } else { hi };
        let mut m = ps_block_mask(pspk, nps, kb, kall, q, bend, Ghost(sv));
        let ghost mut pos: int = 0;
        while m != 0
            invariant
                ps_cols_ok(pspk, pssk, psaq, nps, sv), kset_ok(*kb, keys, kall, sv), keys_decide(keys, sv, ps), kb_ok(*fkb, fks),
                fkeys_decide(fks, sv, ps), lo <= q < bend <= hi <= nps, bend - q <= 64, f == inp(sv, ps), pfirst ==> !kall,
                0 <= pos <= bend - q, n <= q + pos - lo, flat@.len() == 3 * n,
                ka == crate::agent::tables::pspk(sv), kb2 == crate::agent::tables::pssk(sv), kc == ps_c(sv),
                forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (pos <= u && (u as int) < bend - q && pcand(sv, *kb, kall, q + u)),
                trip_at(flat@, 0, n as int, ka, kb2, kc, qrows(sv, ps, lo as int, q + pos)),
            decreases bend - q - pos,
        {
            proof { lemma_first_bit(m); }
            let t = tz64(m);
            let r = q + t as usize;
            proof {
                // the rows from `pos` to `t` fail the coarse filter: not a matching part's
                assert forall|l: int| q + pos <= l < r implies !#[trigger] f(l) by {
                    let u = (l - q) as u64;
                    assert(u < t);
                    assert(!bit(m, u));
                    if f(l) {
                        if !kall {
                            assert(keys.contains(crate::agent::tables::pspk(sv)[l] as int));
                            lemma_key_coarse(*kb, keys, crate::agent::tables::pspk(sv)[l] as int);
                        }
                    }
                }
                lemma_range_filter_skip(lo as int, q + pos, r as int, f);
                assert(bit(m, t as u64));
            }
            let v = pspk[r];
            // `pfirst` (a bitmap): the part's exact test first, one probe without reading the supplier column;
            // else the supplier set first (one probe of a set that fits a cache), the part's hashed test only
            // for the rows it passes
            let hit = if pfirst {
                kb_exact(kb, v, Ghost(keys)) && kb_has(fkb, pssk[r], Ghost(fks))
            } else {
                kb_has(fkb, pssk[r], Ghost(fks)) && (kall || kb_exact(kb, v, Ghost(keys)))
            };
            proof {
                if kall { assert(keys.contains(pspk@[r as int] as int)); }
                assert(hit == f(r as int));
                assert(qrows(sv, ps, lo as int, r as int + 1) == if hit { qrows(sv, ps, lo as int, r as int).push(r as int) }
                    else { qrows(sv, ps, lo as int, r as int) });
            }
            if hit {
                trip_push(&mut flat, n, v, pssk[r], psaq[r], Ghost(ka), Ghost(kb2), Ghost(kc), Ghost(qrows(sv, ps, lo as int, r as int)), Ghost(r as int));
                n = n + 1;
            }
            let ghost m0 = m;
            m = m & (m - 1);
            proof {
                pos = t as int + 1;
                assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (pos <= u && (u as int) < bend - q && pcand(sv, *kb, kall, q + u)) by {
                    lemma_clear_lowest(m0, t as u64, u);
                }
            }
        }
        proof {
            assert forall|l: int| q + pos <= l < bend implies !#[trigger] f(l) by {
                let u = (l - q) as u64;
                lemma_bit_zero(u);
                assert(!bit(m, u));
                if f(l) {
                    if !kall {
                        assert(keys.contains(crate::agent::tables::pspk(sv)[l] as int));
                        lemma_key_coarse(*kb, keys, crate::agent::tables::pspk(sv)[l] as int);
                    }
                }
            }
            lemma_range_filter_skip(lo as int, q + pos, bend as int, f);
        }
        q = bend;
    }
    (flat, n)
}

/// The partsupp rows `lo..hi` whose part matches, as a flat list of triples (part key, supplier key, availability).
pub fn ps_collect(pspk: &[i64], pssk: &[i64], psaq: &[i64], nps: usize, kb: &KeyBits, kall: bool, fkb: &KeyBits, lo: usize, hi: usize,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(keys): Ghost<Seq<int>>, Ghost(fks): Ghost<Seq<int>>)
    -> (r: (Vec<i64>, usize))
    requires
        ps_cols_ok(pspk, pssk, psaq, nps, sv), kset_ok(*kb, keys, kall, sv), keys_decide(keys, sv, ps), kb_ok(*fkb, fks),
        fkeys_decide(fks, sv, ps), lo <= hi <= nps,
    ensures
        trip_at(r.0@, 0, r.1 as int, crate::agent::tables::pspk(sv), crate::agent::tables::pssk(sv), ps_c(sv), qrows(sv, ps, lo as int, hi as int)),
        r.0@.len() == 3 * r.1,
{
    if kall {
        ps_collect_k(pspk, pssk, psaq, nps, kb, true, false, fkb, lo, hi, Ghost(sv), Ghost(ps), Ghost(keys), Ghost(fks))
    } else if kb.dense {
        ps_collect_k(pspk, pssk, psaq, nps, kb, false, true, fkb, lo, hi, Ghost(sv), Ghost(ps), Ghost(keys), Ghost(fks))
    } else {
        ps_collect_k(pspk, pssk, psaq, nps, kb, false, false, fkb, lo, hi, Ghost(sv), Ghost(ps), Ghost(keys), Ghost(fks))
    }
}

} // verus!
