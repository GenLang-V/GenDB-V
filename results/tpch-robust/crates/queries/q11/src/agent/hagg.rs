//! Grouping by hash (`hash_groups`): the entries `(v, k)[0, n)` summed per key in an open-addressing table, the
//! groups written back to `(v, k)[0, g)` in first-seen order.
//!
//! Table: the slots `[0, tl)` of the parallel vectors `tk` (key), `ts` (sum), `te` (epoch). A slot is live when its
//! epoch is the call's epoch `ep`; every slot of a fresh table has an older epoch, so a table serves later calls
//! (with larger epochs) without being cleared. `ord[0, g)` lists the live slots in the order their keys were first
//! seen. The home slot of key `k` is `home(k, tlg)`, the top `tlg` bits of `k * HMUL2 mod 2^64`; a key lives in the
//! first slot at or after its home that is not live or holds the key (linear probing, no wraparound), so every slot
//! from a live key's home up to its slot is live: a key is absent when its probe reaches a slot that is not live.
//!
//! Cost bound: the probes past the home slot are counted, and the call gives up (`None`, the entries untouched)
//! when they reach `budget` or when a probe would leave the table; the caller then groups by sorting. A key set
//! that collides in the hash thus costs at most `budget` probes more than the sort.
use vstd::prelude::*;
use crate::spec::numeric::abs;
use crate::agent::groups::*;
use crate::agent::runs::*;
use crate::agent::scan::imax;
use crate::agent::common::msort::pairs;

verus! {

/// The multiplier of the table hash (odd; another constant than the partition hash `scan::HMUL`).
pub const HMUL2: u64 = 0xD6E8_FEB8_6659_FD93;

/// The home slot of key `k` in a table of `2^tlg` home slots.
pub open spec fn home(k: i64, tlg: u64) -> int {
    ((((k as u64) as u128 * (HMUL2 as u128)) as u64) >> ((64 - tlg) as u64)) as int
}

/// The home slot of key `k`.
#[inline(always)]
pub fn home_slot(k: i64, tlg: u64) -> (h: u64)
    requires 1 <= tlg <= 63,
    ensures h == home(k, tlg),
    no_unwind
{
    let a: u128 = (k as u64) as u128;
    let m: u128 = HMUL2 as u128;
    proof {
        assert(a * m <= 0xFFFF_FFFF_FFFF_FFFFu128 * 0xFFFF_FFFF_FFFF_FFFFu128) by (nonlinear_arith)
            requires a <= 0xFFFF_FFFF_FFFF_FFFFu128, m <= 0xFFFF_FFFF_FFFF_FFFFu128;
    }
    let x: u64 = (a * m) as u64;
    x >> (64 - tlg)
}

/// The same sums and the same keys per key.
pub open spec fn same_groups(out: Seq<(int, int)>, inp: Seq<(int, int)>) -> bool {
    &&& forall|key: int| #[trigger] rs_sum(out, key) == rs_sum(inp, key)
    &&& forall|key: int| #[trigger] rs_has(out, key) == rs_has(inp, key)
}

/// A key's sum is at most the mass in absolute value.
pub proof fn lemma_sum_abs(rs: Seq<(int, int)>, key: int)
    ensures -rs_abs(rs) <= rs_sum(rs, key) <= rs_abs(rs),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_sum_abs(rs.drop_last(), key);
    }
}

/// The table invariant after the first `i` entries of `inp`: live slots (epoch `ep`) are listed once each in
/// `ord[0, g)`, hold distinct keys with their sums over `inp[0, i)`, and are reachable from their home slots; the keys
/// of `inp[0, i)` are exactly the live keys.
pub open spec fn table_ok(tk: Seq<i64>, ts: Seq<i128>, te: Seq<u32>, ord: Seq<usize>, g: int, ep: u32, tlg: u64,
    inp: Seq<(int, int)>, i: int) -> bool
{
    let tl = te.len() as int;
    &&& tk.len() == tl && ts.len() == tl && 0 <= g <= ord.len()
    &&& forall|s: int| 0 <= s < tl ==> #[trigger] te[s] <= ep
    &&& forall|j: int| 0 <= j < g ==> (#[trigger] ord[j]) < tl && te[ord[j] as int] == ep
    &&& forall|a: int, b: int| 0 <= a < b < g ==> #[trigger] ord[a] != #[trigger] ord[b]
    &&& forall|s: int| 0 <= s < tl && #[trigger] te[s] == ep ==> exists|j: int| 0 <= j < g && #[trigger] ord[j] == s
    &&& forall|s: int| 0 <= s < tl && #[trigger] te[s] == ep ==> home(tk[s], tlg) <= s
    &&& forall|s: int, x: int| #![trigger te[x], home(tk[s], tlg)]
        0 <= s < tl && te[s] == ep && home(tk[s], tlg) <= x < s ==> te[x] == ep
    &&& forall|s1: int, s2: int| 0 <= s1 < tl && 0 <= s2 < tl && s1 != s2 && #[trigger] te[s1] == ep
        && #[trigger] te[s2] == ep ==> tk[s1] != tk[s2]
    &&& forall|s: int| 0 <= s < tl && #[trigger] te[s] == ep ==> ts[s] as int == rs_sum(inp.take(i), tk[s] as int)
    &&& forall|key: int| #[trigger] rs_has(inp.take(i), key)
        <==> exists|s: int| 0 <= s < tl && te[s] == ep && #[trigger] tk[s] as int == key
}

/// Group `(v, k)[0, n)` by key in the table (see the module header). `Some(g)`: the groups in `(v, k)[0, g)`, distinct
/// keys with the sums and keys of the entries. `None`: the entries are untouched. Either way every slot's epoch is
/// at most `ep` afterwards.
pub fn hash_groups(v: &mut Vec<i128>, k: &mut Vec<i64>, n: usize, tk: &mut Vec<i64>, ts: &mut Vec<i128>,
    te: &mut Vec<u32>, ord: &mut Vec<usize>, ep: u32, tlg: u64, budget: usize) -> (r: Option<usize>)
    requires
        n <= old(v)@.len(), old(v)@.len() == old(k)@.len(),
        old(tk)@.len() == old(te)@.len(), old(ts)@.len() == old(te)@.len(), old(ord)@.len() >= n,
        1 <= tlg <= 63,
        forall|s: int| 0 <= s < old(te)@.len() ==> #[trigger] old(te)@[s] < ep,
        rs_abs(pairs(old(v)@, old(k)@, 0, n as int)) <= imax(),
    ensures
        final(v)@.len() == old(v)@.len(), final(k)@.len() == old(k)@.len(),
        final(tk)@.len() == old(tk)@.len(), final(ts)@.len() == old(ts)@.len(), final(te)@.len() == old(te)@.len(),
        final(ord)@.len() == old(ord)@.len(),
        forall|s: int| 0 <= s < final(te)@.len() ==> #[trigger] final(te)@[s] <= ep,
        r is None ==> final(v)@ == old(v)@ && final(k)@ == old(k)@,
        r matches Some(g) ==> g <= n && distinct(pairs(final(v)@, final(k)@, 0, g as int))
            && same_groups(pairs(final(v)@, final(k)@, 0, g as int), pairs(old(v)@, old(k)@, 0, n as int)),
    no_unwind
{
    let ghost inp = pairs(v@, k@, 0, n as int);
    let ghost v0 = v@;
    let ghost k0 = k@;
    let ghost olen = ord@.len();
    let tl = te.len();
    let mut g: usize = 0;
    let mut probes: usize = 0;
    let mut i: usize = 0;
    proof {
        assert(inp.take(0) =~= Seq::<(int, int)>::empty());
        assert forall|key: int| #[trigger] rs_has(inp.take(0), key)
            <==> exists|s: int| 0 <= s < tl && te@[s] == ep && #[trigger] tk@[s] as int == key by {}
    }
    while i < n
        invariant
            n <= v@.len(), v@.len() == k@.len(), inp == pairs(v@, k@, 0, n as int), v@ == v0, k@ == k0,
            tl == te@.len(), tk@.len() == tl, ts@.len() == tl, ord@.len() >= n, ord@.len() == olen,
            tl == old(te)@.len(), old(tk)@.len() == tl, old(ts)@.len() == tl, olen == old(ord)@.len(),
            1 <= tlg <= 63, rs_abs(inp) <= imax(),
            g <= i <= n,
            table_ok(tk@, ts@, te@, ord@, g as int, ep, tlg, inp, i as int),
        decreases n - i,
    {
        let key = k[i];
        let val = v[i];
        let ghost pre = inp.take(i as int);
        proof {
            assert(inp[i as int] == (val as int, key as int));
            assert(inp.take(i + 1) =~= pre.push(inp[i as int]));
            lemma_abs_prefix(inp, i + 1);
        }
        let h = home_slot(key, tlg);
        if h >= tl as u64 {
            return None;
        }
        let mut s: usize = h as usize;
        while s < tl && probes < budget && te[s] == ep && tk[s] != key
            invariant
                tl == te@.len(), tk@.len() == tl, h <= s, s <= tl, h == home(key, tlg),
                forall|x: int| h <= x < s ==> #[trigger] te@[x] == ep && tk@[x] != key,
            decreases tl - s,
        {
            s = s + 1;
            probes = probes + 1;
        }
        if s >= tl || probes >= budget {
            return None;
        }
        let ghost tk0 = tk@;
        let ghost ts0 = ts@;
        let ghost te0 = te@;
        let ghost ord0 = ord@;
        if te[s] == ep {
            // the key's slot: add the entry
            proof {
                assert(tk@[s as int] == key);
                lemma_rs_push(pre, inp[i as int], key as int);
                lemma_sum_abs(inp.take(i + 1), key as int);
            }
            let cur = ts[s];
            ts[s] = cur + val;
            proof {
                assert forall|s2: int| 0 <= s2 < tl && #[trigger] te@[s2] == ep
                    implies ts@[s2] as int == rs_sum(inp.take(i + 1), tk@[s2] as int) by {
                    lemma_rs_push(pre, inp[i as int], tk@[s2] as int);
                    if s2 != s {
                        assert(tk@[s2] != tk@[s as int]);
                    }
                }
                assert forall|kk: int| #[trigger] rs_has(inp.take(i + 1), kk)
                    <==> exists|s2: int| 0 <= s2 < tl && te@[s2] == ep && #[trigger] tk@[s2] as int == kk by {
                    lemma_rs_push(pre, inp[i as int], kk);
                    if kk == key as int {
                        assert(te@[s as int] == ep && tk@[s as int] as int == kk);
                    }
                }
            }
        } else {
            // a slot that is not live: the key is absent, it takes the slot
            proof {
                assert forall|s1: int| 0 <= s1 < tl && te@[s1] == ep implies tk@[s1] != key by {
                    if tk@[s1] == key {
                        assert(home(tk@[s1], tlg) <= s1);
                        assert(home(tk@[s1], tlg) == h as int);
                        if s1 < s {
                            assert(te@[s1] == ep && tk@[s1] != key);
                        } else if s1 > s {
                            assert(home(tk@[s1], tlg) <= s as int && (s as int) < s1);
                            assert(te@[s as int] == ep);
                        }
                    }
                }
                assert(!rs_has(pre, key as int));
                assert forall|x: int| 0 <= x < pre.len() implies (#[trigger] pre[x]).1 != key as int by {
                    if pre[x].1 == key as int {
                        assert(rs_has(pre, key as int));
                    }
                }
                lemma_rs_absent(pre, key as int);
                lemma_rs_push(pre, inp[i as int], key as int);
                assert forall|j: int| 0 <= j < g implies #[trigger] ord@[j] != s by {
                    assert(te@[ord@[j] as int] == ep);
                }
            }
            te[s] = ep;
            tk[s] = key;
            ts[s] = val;
            ord[g] = s;
            proof {
                let g1 = g + 1;
                assert(te@[s as int] == ep && tk@[s as int] == key && ts@[s as int] == val && ord@[g as int] == s);
                assert forall|x: int| 0 <= x < tl && x != s implies te@[x] == te0[x] && tk@[x] == tk0[x] && ts@[x] == ts0[x] by {}
                assert forall|j: int| 0 <= j < g implies ord@[j] == ord0[j] by {}
                assert forall|x: int| 0 <= x < tl implies #[trigger] te@[x] <= ep by {
                    if x != s { assert(te0[x] <= ep); }
                }
                assert forall|j: int| 0 <= j < g1 implies (#[trigger] ord@[j]) < tl && te@[ord@[j] as int] == ep by {
                    if j < g { assert(ord@[j] == ord0[j]); assert(te0[ord0[j] as int] == ep); }
                }
                assert forall|a: int, b: int| 0 <= a < b < g1 implies #[trigger] ord@[a] != #[trigger] ord@[b] by {
                    if b < g { assert(ord@[a] == ord0[a] && ord@[b] == ord0[b]); }
                    else { assert(ord@[a] == ord0[a]); assert(te0[ord0[a] as int] == ep); }
                }
                assert forall|x: int| 0 <= x < tl && #[trigger] te@[x] == ep implies exists|j: int| 0 <= j < g1 && #[trigger] ord@[j] == x by {
                    if x == s {
                        assert(ord@[g as int] == x);
                    } else {
                        assert(te0[x] == ep);
                        let j = choose|j: int| 0 <= j < g && #[trigger] ord0[j] == x;
                        assert(ord@[j] == x);
                    }
                }
                assert forall|x: int| 0 <= x < tl && #[trigger] te@[x] == ep implies home(tk@[x], tlg) <= x by {
                    if x != s { assert(te0[x] == ep); }
                }
                assert forall|s1: int, x: int| #![trigger te@[x], home(tk@[s1], tlg)]
                    0 <= s1 < tl && te@[s1] == ep && home(tk@[s1], tlg) <= x < s1 implies te@[x] == ep by {
                    if s1 == s {
                        assert(te0[x] == ep);
                    } else {
                        assert(te0[s1] == ep && home(tk0[s1], tlg) <= x < s1);
                        assert(te0[x] == ep);
                        if x != s { assert(te@[x] == te0[x]); }
                    }
                }
                assert forall|s1: int, s2: int| 0 <= s1 < tl && 0 <= s2 < tl && s1 != s2 && #[trigger] te@[s1] == ep
                    && #[trigger] te@[s2] == ep implies tk@[s1] != tk@[s2] by {
                    if s1 != s && s2 != s {
                        assert(te0[s1] == ep && te0[s2] == ep);
                    } else if s1 == s {
                        assert(te0[s2] == ep);
                        assert(tk0[s2] != key);
                    } else {
                        assert(te0[s1] == ep);
                        assert(tk0[s1] != key);
                    }
                }
                assert forall|x: int| 0 <= x < tl && #[trigger] te@[x] == ep
                    implies ts@[x] as int == rs_sum(inp.take(i + 1), tk@[x] as int) by {
                    lemma_rs_push(pre, inp[i as int], tk@[x] as int);
                    if x != s {
                        assert(te0[x] == ep);
                        assert(tk0[x] != key);
                    }
                }
                assert forall|kk: int| #[trigger] rs_has(inp.take(i + 1), kk)
                    <==> exists|s2: int| 0 <= s2 < tl && te@[s2] == ep && #[trigger] tk@[s2] as int == kk by {
                    lemma_rs_push(pre, inp[i as int], kk);
                    if kk == key as int {
                        assert(te@[s as int] == ep && tk@[s as int] as int == kk);
                    } else {
                        if rs_has(pre, kk) {
                            let s2 = choose|s2: int| 0 <= s2 < tl && te0[s2] == ep && #[trigger] tk0[s2] as int == kk;
                            assert(s2 != s);
                            assert(te@[s2] == ep && tk@[s2] as int == kk);
                        }
                        if exists|s2: int| 0 <= s2 < tl && te@[s2] == ep && #[trigger] tk@[s2] as int == kk {
                            let s2 = choose|s2: int| 0 <= s2 < tl && te@[s2] == ep && #[trigger] tk@[s2] as int == kk;
                            assert(s2 != s);
                            assert(te0[s2] == ep && tk0[s2] as int == kk);
                        }
                    }
                }
            }
            g = g + 1;
        }
        i = i + 1;
    }
    proof {
        assert(inp.take(n as int) =~= inp);
    }
    // the groups, in first-seen order, over the entries already read
    let ghost tkf = tk@;
    let ghost tsf = ts@;
    let ghost tef = te@;
    let ghost ordf = ord@;
    let mut j: usize = 0;
    while j < g
        invariant
            g <= n, n <= v@.len(), v@.len() == k@.len(), v@.len() == v0.len(), tk@ == tkf, ts@ == tsf, te@ == tef,
            ord@ == ordf, ord@.len() == olen, tl == tef.len(), j <= g, inp.take(n as int) == inp,
            table_ok(tkf, tsf, tef, ordf, g as int, ep, tlg, inp, n as int),
            forall|x: int| 0 <= x < j ==> #[trigger] v@[x] == tsf[ordf[x] as int] && k@[x] == tkf[ordf[x] as int],
        decreases g - j,
    {
        let sl = ord[j];
        proof {
            assert(ordf[j as int] < tl);
        }
        let ghost vb = v@;
        let ghost kb = k@;
        v[j] = ts[sl];
        k[j] = tk[sl];
        proof {
            assert(v@[j as int] == tsf[ordf[j as int] as int] && k@[j as int] == tkf[ordf[j as int] as int]);
            assert forall|x: int| 0 <= x < j + 1 implies #[trigger] v@[x] == tsf[ordf[x] as int] && k@[x] == tkf[ordf[x] as int] by {
                if x < j {
                    assert(v@[x] == vb[x] && k@[x] == kb[x]);
                }
            }
        }
        j = j + 1;
    }
    let ghost out = pairs(v@, k@, 0, g as int);
    proof {
        assert forall|x: int| 0 <= x < g implies #[trigger] out[x] == (tsf[ordf[x] as int] as int, tkf[ordf[x] as int] as int) by {
            assert(v@[x] == tsf[ordf[x] as int]);
        }
        assert forall|a: int, b: int| 0 <= a < out.len() && 0 <= b < out.len() && a != b
            implies (#[trigger] out[a]).1 != (#[trigger] out[b]).1 by {
            assert(out[a] == (tsf[ordf[a] as int] as int, tkf[ordf[a] as int] as int));
            assert(out[b] == (tsf[ordf[b] as int] as int, tkf[ordf[b] as int] as int));
            if a < b { assert(ordf[a] != ordf[b]); } else { assert(ordf[b] != ordf[a]); }
            assert(tef[ordf[a] as int] == ep && tef[ordf[b] as int] == ep);
        }
        assert forall|key: int| #[trigger] rs_has(out, key) == rs_has(inp, key) by {
            if rs_has(out, key) {
                let a = choose|a: int| 0 <= a < out.len() && #[trigger] out[a].1 == key;
                assert(out[a] == (tsf[ordf[a] as int] as int, tkf[ordf[a] as int] as int));
                assert(tef[ordf[a] as int] == ep);
                assert(tkf[ordf[a] as int] as int == key);
            }
            if rs_has(inp, key) {
                assert(rs_has(inp.take(n as int), key));
                let s = choose|s: int| 0 <= s < tl && tef[s] == ep && #[trigger] tkf[s] as int == key;
                let a = choose|a: int| 0 <= a < g && #[trigger] ordf[a] == s;
                assert(out[a] == (tsf[ordf[a] as int] as int, tkf[ordf[a] as int] as int));
                assert(out[a].1 == key);
            }
        }
        assert forall|key: int| #[trigger] rs_sum(out, key) == rs_sum(inp, key) by {
            if rs_has(out, key) {
                let a = choose|a: int| 0 <= a < out.len() && #[trigger] out[a].1 == key;
                assert(out[a] == (tsf[ordf[a] as int] as int, tkf[ordf[a] as int] as int));
                assert(tef[ordf[a] as int] == ep);
                lemma_distinct_sum(out, a);
            } else {
                assert forall|x: int| 0 <= x < out.len() implies (#[trigger] out[x]).1 != key by {}
                lemma_rs_absent(out, key);
                assert(rs_has(inp.take(n as int), key) == rs_has(inp, key));
                assert(!rs_has(inp, key));
                assert forall|x: int| 0 <= x < inp.len() implies (#[trigger] inp[x]).1 != key by {
                    if inp[x].1 == key { assert(rs_has(inp, key)); }
                }
                lemma_rs_absent(inp, key);
            }
        }
    }
    Some(g)
}

} // verus!
