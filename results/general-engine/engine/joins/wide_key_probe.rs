//! The probe of `typed_key_join`'s hash joins: `from_block.rs`'s parallel integer-key probe (`IProbe`, `int_probe_pieces`)
//! with 128-bit keys, so that a key column may be a 64-bit integer, code or numeric column (`from_block::KCol`) or a
//! numeric column of 128-bit coefficients (`PCol::W`), and with build entries that match nothing (`valid`): a build
//! value equal to no stored key. The hash uses the low 64 bits of every key; a match compares all keys exactly.
use vstd::prelude::*;
use std::sync::Arc;
use crate::agent::joins::from_block::{
    KCol, kcol_len, kcol_at, kcol_get, kcol_len_exec, HSEED, hbucket, table_ok, mix_exec, bucket_of, CHAIN_END,
    take_usize, take_u32, Piece, pcs_s, pcs_w, pieces_ok, pieces_slt, pieces_wlt, lemma_pcs_push, chunk_cap
};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_cbnd};
use crate::agent::support::hash_mixing::mix64;

verus! {

/// A probe key column: an integer key column (`KCol`) read as `i128`, or 128-bit numeric coefficients.
#[derive(Clone, Copy)]
pub enum PCol {
    K(KCol),
    W(&'static [i128]),
}

pub open spec fn pcol_len(c: PCol) -> int {
    match c {
        PCol::K(k) => kcol_len(k),
        PCol::W(v) => v@.len() as int,
    }
}

pub open spec fn pcol_at(c: PCol, j: int) -> i128 {
    match c {
        PCol::K(k) => kcol_at(k, j) as i128,
        PCol::W(v) => v@[j],
    }
}

#[inline(always)]
pub fn pcol_get(c: &PCol, j: usize) -> (r: i128)
    requires j < pcol_len(*c),
    ensures r == pcol_at(*c, j as int),
    no_unwind
{
    match c {
        PCol::K(k) => kcol_get(k, j) as i128,
        PCol::W(v) => v[j],
    }
}

pub fn pcol_len_exec(c: &PCol) -> (r: usize)
    ensures r == pcol_len(*c),
{
    match c {
        PCol::K(k) => kcol_len_exec(k),
        PCol::W(v) => v.len(),
    }
}

/// The read-only state of an integer-key probe (shared by the probe tasks): the chained hash table over the build
/// keys and, per key, the probe column and the joined input whose ids index it.
pub struct WProbe {
    pub nk: usize,
    pub m: usize,
    pub cnt: usize,
    pub bmask: u64,
    pub head: Vec<u32>,
    pub next: Vec<u32>,
    /// `bkeys[k][i]`: key `k` of build entry `i`.
    pub bkeys: Vec<Vec<i128>>,
    /// `valid[i]`: build entry `i` can match (an entry with a key value equal to no key is never matched).
    pub valid: Vec<bool>,
    pub pcols: Vec<PCol>,
    /// `plens[k]`: the length of `pcols[k]` (slice lengths are not `no_unwind`).
    pub plens: Vec<usize>,
    /// `px[k]`: the joined input whose ids index `pcols[k]`.
    pub px: Vec<usize>,
    /// `bh[i]`: the composite hash of build entry `i`'s keys (a chain entry of another hash is skipped unread).
    pub bh: Vec<u64>,
}

pub open spec fn wkv(p: WProbe, i: int) -> Seq<i128> {
    Seq::new(p.nk as nat, |k: int| p.bkeys@[k]@[i])
}

pub open spec fn wpk(p: WProbe, ids: Seq<Vec<u32>>, r: int) -> Seq<i128> {
    Seq::new(p.nk as nat, |k: int| pcol_at(p.pcols@[k], ids[p.px@[k] as int]@[r] as int))
}

pub open spec fn whash(xs: Seq<i128>) -> u64
    decreases xs.len(),
{
    if xs.len() == 0 { HSEED } else { mix64(whash(xs.drop_last()), xs.last() as u64) }
}

pub open spec fn wbk(p: WProbe) -> Seq<u32> {
    Seq::new(p.m as nat, |i: int| hbucket(whash(wkv(p, i)), p.bmask))
}

pub open spec fn wmatch(p: WProbe, ids: Seq<Vec<u32>>, r: int, i: int) -> bool {
    p.valid@[i] && wpk(p, ids, r) == wkv(p, i)
}

pub open spec fn wprobe_wf(p: WProbe, ids: Seq<Vec<u32>>) -> bool {
    &&& p.bkeys@.len() == p.nk
    &&& p.valid@.len() == p.m
    &&& p.pcols@.len() == p.nk
    &&& p.plens@.len() == p.nk
    &&& p.px@.len() == p.nk
    &&& forall|k: int| 0 <= k < p.nk ==> (#[trigger] p.bkeys@[k])@.len() == p.m
    &&& forall|k: int| 0 <= k < p.nk ==> #[trigger] p.plens@[k] as int == pcol_len(p.pcols@[k])
    &&& forall|k: int| 0 <= k < p.nk ==> (#[trigger] p.px@[k]) < ids.len() && ids[p.px@[k] as int]@.len() == p.cnt
    &&& forall|k: int, r: int| 0 <= k < p.nk && 0 <= r < p.cnt ==> (#[trigger] ids[p.px@[k] as int]@[r]) < p.plens@[k]
    &&& table_ok(wbk(p), p.bmask, p.head@, p.next@)
    &&& p.bh@.len() == p.m
    &&& forall|i: int| 0 <= i < p.m ==> #[trigger] p.bh@[i] == whash(wkv(p, i))
}

#[inline(always)]
pub fn wkey_hash(p: &WProbe, ids: &Vec<Vec<u32>>, r: usize) -> (h: u64)
    requires wprobe_wf(*p, ids@), r < p.cnt,
    ensures h == whash(wpk(*p, ids@, r as int)),
    no_unwind
{
    let ghost s = wpk(*p, ids@, r as int);
    let nk = p.nk;
    let mut h: u64 = HSEED;
    let mut k: usize = 0;
    proof { assert(s.subrange(0, 0) =~= Seq::<i128>::empty()); }
    while k < nk
        invariant
            wprobe_wf(*p, ids@),
            r < p.cnt,
            nk == p.nk,
            k <= nk,
            s == wpk(*p, ids@, r as int),
            h == whash(s.subrange(0, k as int)),
        decreases nk - k,
    {
        let x = ids[p.px[k]][r];
        proof { assert(x < p.plens@[k as int]); }
        let v = pcol_get(&p.pcols[k], x as usize);
        proof {
            assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k as int));
            assert(s.subrange(0, k + 1).last() == v);
        }
        h = mix_exec(h, v as u64);
        k = k + 1;
    }
    proof { assert(s.subrange(0, nk as int) =~= s); }
    h
}

#[inline(always)]
pub fn wkey_eq(p: &WProbe, ids: &Vec<Vec<u32>>, r: usize, i: usize) -> (b: bool)
    requires wprobe_wf(*p, ids@), r < p.cnt, i < p.m,
    ensures b == wmatch(*p, ids@, r as int, i as int),
    no_unwind
{
    if !p.valid[i] {
        return false;
    }
    let nk = p.nk;
    let mut k: usize = 0;
    while k < nk
        invariant
            wprobe_wf(*p, ids@),
            p.valid@[i as int],
            r < p.cnt,
            i < p.m,
            nk == p.nk,
            k <= nk,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] wpk(*p, ids@, r as int)[k2] == wkv(*p, i as int)[k2],
        decreases nk - k,
    {
        let x = ids[p.px[k]][r];
        proof { assert(x < p.plens@[k as int]); }
        let v = pcol_get(&p.pcols[k], x as usize);
        if v != p.bkeys[k][i] {
            proof { assert(wpk(*p, ids@, r as int)[k as int] != wkv(*p, i as int)[k as int]); }
            return false;
        }
        k = k + 1;
    }
    proof { assert(wpk(*p, ids@, r as int) =~= wkv(*p, i as int)); }
    true
}

/// The first `n` entries of `s, c` are exactly the pairs (listed tuple, build entry) with equal keys of the
/// listed tuples `lo .. hi`, ordered by tuple and then by decreasing entry.
pub open spec fn wout_pre(p: WProbe, ids: Seq<Vec<u32>>, lo: int, hi: int, s: Seq<usize>, c: Seq<u32>, n: int) -> bool {
    &&& 0 <= n <= s.len()
    &&& n <= c.len()
    &&& forall|q: int| 0 <= q < n ==> lo <= #[trigger] s[q] < hi && (c[q] as int) < p.m && wmatch(p, ids, s[q] as int, c[q] as int)
    &&& forall|q1: int, q2: int| 0 <= q1 < q2 < n ==> #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && c[q1] > c[q2])
    &&& forall|r: int, i: int| lo <= r < hi && 0 <= i < p.m && #[trigger] wmatch(p, ids, r, i) ==>
            exists|q: int| 0 <= q < n && s[q] == r && c[q] == i
}

pub open spec fn wout_ok(p: WProbe, ids: Seq<Vec<u32>>, lo: int, hi: int, s: Seq<usize>, c: Seq<u32>) -> bool {
    &&& s.len() == c.len()
    &&& wout_pre(p, ids, lo, hi, s, c, s.len() as int)
}

pub proof fn lemma_wout_same(p: WProbe, ids: Seq<Vec<u32>>, lo: int, hi: int, s0: Seq<usize>, c0: Seq<u32>, s: Seq<usize>,
    c: Seq<u32>, n: int)
    requires
        wout_pre(p, ids, lo, hi, s0, c0, n),
        n <= s.len(),
        n <= c.len(),
        forall|q: int| 0 <= q < n ==> s[q] == s0[q] && c[q] == c0[q],
    ensures
        wout_pre(p, ids, lo, hi, s, c, n),
{
    assert forall|q: int| 0 <= q < n implies lo <= #[trigger] s[q] < hi && (c[q] as int) < p.m && wmatch(p, ids, s[q] as int, c[q] as int) by {
        assert(s[q] == s0[q]);
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < n implies #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && c[q1] > c[q2]) by {
        assert(s0[q1] < s0[q2] || (s0[q1] == s0[q2] && c0[q1] > c0[q2]));
    }
    assert forall|r: int, i: int| lo <= r < hi && 0 <= i < p.m && #[trigger] wmatch(p, ids, r, i) implies
        exists|q: int| 0 <= q < n && s[q] == r && c[q] == i by {
        let q = choose|q: int| 0 <= q < n && s0[q] == r && c0[q] == i;
        assert(s[q] == r && c[q] == i);
    }
}

pub proof fn lemma_wout_row(p: WProbe, ids: Seq<Vec<u32>>, lo: int, r: int, s: Seq<usize>, c: Seq<u32>, used: int, u: int)
    requires
        lo <= r,
        wout_pre(p, ids, lo, r, s, c, used),
        used <= u <= s.len(),
        u <= c.len(),
        forall|q: int| used <= q < u ==> #[trigger] s[q] == r && (c[q] as int) < p.m && wmatch(p, ids, r, c[q] as int),
        forall|q1: int, q2: int| used <= q1 < q2 < u ==> #[trigger] c[q1] > #[trigger] c[q2],
        forall|i: int| 0 <= i < p.m && wmatch(p, ids, r, i) ==> exists|q: int| used <= q < u && c[q] == i,
    ensures
        wout_pre(p, ids, lo, r + 1, s, c, u),
{
    assert forall|q: int| 0 <= q < u implies lo <= #[trigger] s[q] < r + 1 && (c[q] as int) < p.m && wmatch(p, ids, s[q] as int, c[q] as int) by {
        if q >= used {
            assert(s[q] == r);
        }
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < u implies #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && c[q1] > c[q2]) by {
        if q2 < used {
        } else if q1 < used {
            assert(s[q1] < r);
            assert(s[q2] == r);
        } else {
            assert(s[q1] == r && s[q2] == r);
            assert(c[q1] > c[q2]);
        }
    }
    assert forall|r2: int, i: int| lo <= r2 < r + 1 && 0 <= i < p.m && #[trigger] wmatch(p, ids, r2, i) implies
        exists|q: int| 0 <= q < u && s[q] == r2 && c[q] == i by {
        if r2 < r {
            let q = choose|q: int| 0 <= q < used && s[q] == r2 && c[q] == i;
        } else {
            let q = choose|q: int| used <= q < u && c[q] == i;
            assert(s[q] == r2);
        }
    }
}

pub proof fn lemma_wout_concat(p: WProbe, ids: Seq<Vec<u32>>, a: int, b: int, d: int, s1: Seq<usize>, c1: Seq<u32>,
    s2: Seq<usize>, c2: Seq<u32>, n2: int)
    requires
        a <= b <= d,
        wout_ok(p, ids, a, b, s1, c1),
        wout_pre(p, ids, b, d, s2, c2, n2),
    ensures
        wout_ok(p, ids, a, d, s1 + s2.subrange(0, n2), c1 + c2.subrange(0, n2)),
{
    let s = s1 + s2.subrange(0, n2);
    let c = c1 + c2.subrange(0, n2);
    let l1 = s1.len() as int;
    assert(s.len() == l1 + n2);
    assert(c.len() == l1 + n2);
    assert forall|q: int| 0 <= q < s.len() implies (q < l1 ==> s[q] == s1[q] && c[q] == c1[q])
        && (q >= l1 ==> s[q] == s2[q - l1] && c[q] == c2[q - l1]) by {}
    assert forall|q: int| 0 <= q < s.len() implies a <= #[trigger] s[q] < d && (c[q] as int) < p.m && wmatch(p, ids, s[q] as int, c[q] as int) by {
        if q < l1 {
            assert(s[q] == s1[q] && c[q] == c1[q]);
        } else {
            assert(s[q] == s2[q - l1] && c[q] == c2[q - l1]);
        }
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < s.len() implies #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && c[q1] > c[q2]) by {
        if q2 < l1 {
            assert(s[q1] == s1[q1] && c[q1] == c1[q1]);
            assert(s[q2] == s1[q2] && c[q2] == c1[q2]);
        } else if q1 < l1 {
            assert(s[q1] == s1[q1]);
            assert(s[q2] == s2[q2 - l1]);
            assert(s1[q1] < b);
            assert(b <= s2[q2 - l1]);
        } else {
            assert(s[q1] == s2[q1 - l1] && c[q1] == c2[q1 - l1]);
            assert(s[q2] == s2[q2 - l1] && c[q2] == c2[q2 - l1]);
            assert(s2[q1 - l1] < s2[q2 - l1] || (s2[q1 - l1] == s2[q2 - l1] && c2[q1 - l1] > c2[q2 - l1]));
        }
    }
    assert forall|r: int, i: int| a <= r < d && 0 <= i < p.m && #[trigger] wmatch(p, ids, r, i) implies
        exists|q: int| 0 <= q < s.len() && s[q] == r && c[q] == i by {
        if r < b {
            let q = choose|q: int| 0 <= q < s1.len() && s1[q] == r && c1[q] == i;
            assert(s[q] == r && c[q] == i);
        } else {
            let q = choose|q: int| 0 <= q < n2 && s2[q] == r && c2[q] == i;
            assert(s[q + l1] == r && c[q + l1] == i);
        }
    }
}

/// Listed tuple `r` (key hash `hv`) and build entry `i` have equal keys: an entry of another hash is not read.
#[inline(always)]
fn chain_hit(p: &WProbe, ids: &Vec<Vec<u32>>, r: usize, i: usize, hv: u64) -> (b: bool)
    requires wprobe_wf(*p, ids@), r < p.cnt, i < p.m, hv == whash(wpk(*p, ids@, r as int)),
    ensures b == wmatch(*p, ids@, r as int, i as int),
    no_unwind
{
    if p.bh[i] == hv {
        wkey_eq(p, ids, r, i)
    } else {
        proof {
            if wmatch(*p, ids@, r as int, i as int) {
                assert(wpk(*p, ids@, r as int) == wkv(*p, i as int));
            }
        }
        false
    }
}

/// Probes listed tuples `lo, lo + 1, ...` into the buffers `src, cix` (`no_unwind`: usable in worker bodies):
/// returns `(used, stop)` with the first `used` entries exactly the pairs of tuples `lo .. stop`; `stop < hi` when the
/// buffers are full.
pub fn wprobe_rows(p: &WProbe, ids: &Vec<Vec<u32>>, lo: usize, hi: usize, src: &mut Vec<usize>, cix: &mut Vec<u32>) -> (res: (usize, usize))
    requires
        wprobe_wf(*p, ids@),
        lo <= hi <= p.cnt,
        old(src)@.len() == old(cix)@.len(),
    ensures
        final(src)@.len() == old(src)@.len(),
        final(cix)@.len() == old(cix)@.len(),
        res.0 <= final(src)@.len(),
        lo <= res.1 <= hi,
        wout_pre(*p, ids@, lo as int, res.1 as int, final(src)@, final(cix)@, res.0 as int),
    no_unwind
{
    let cap = src.len();
    let mut used: usize = 0;
    let mut r: usize = lo;
    while r < hi
        invariant
            wprobe_wf(*p, ids@),
            lo <= r <= hi,
            hi <= p.cnt,
            cap == old(src)@.len(),
            cap == old(cix)@.len(),
            src@.len() == cap,
            cix@.len() == cap,
            used <= cap,
            wout_pre(*p, ids@, lo as int, r as int, src@, cix@, used as int),
        decreases hi - r,
    {
        let hv = wkey_hash(p, ids, r);
        let b = bucket_of(hv, p.bmask) as usize;
        let ghost bi = b as int;
        let ghost bks = wbk(*p);
        let ghost s0 = src@;
        let ghost c0 = cix@;
        let mut cur: u32 = p.head[b];
        let mut u: usize = used;
        while cur != CHAIN_END
            invariant
                wprobe_wf(*p, ids@),
                bks == wbk(*p),
                lo <= r < hi,
                hi <= p.cnt,
                cap == old(src)@.len(),
                cap == old(cix)@.len(),
                src@.len() == cap,
                cix@.len() == cap,
                used <= u <= cap,
                0 <= bi <= p.bmask,
                bi == hbucket(whash(wpk(*p, ids@, r as int)), p.bmask) as int,
                hv == whash(wpk(*p, ids@, r as int)),
                wout_pre(*p, ids@, lo as int, r as int, s0, c0, used as int),
                forall|q: int| 0 <= q < used ==> src@[q] == s0[q] && cix@[q] == c0[q],
                cur != CHAIN_END ==> cur < p.m && bks[cur as int] as int == bi,
                forall|q: int| used <= q < u ==> #[trigger] src@[q] == r && (cix@[q] as int) < p.m
                    && wmatch(*p, ids@, r as int, cix@[q] as int) && (cur != CHAIN_END ==> cix@[q] > cur),
                forall|q1: int, q2: int| used <= q1 < q2 < u ==> #[trigger] cix@[q1] > #[trigger] cix@[q2],
                forall|i: int| 0 <= i < p.m && #[trigger] bks[i] as int == bi && (cur == CHAIN_END || i > cur)
                    && wmatch(*p, ids@, r as int, i) ==> exists|q: int| used <= q < u && cix@[q] == i,
            decreases (if cur == CHAIN_END { 0 } else { cur as int + 1 }),
        {
            let i = cur;
            let ghost u0 = u;
            let ghost sp = src@;
            let ghost cp = cix@;
            let hit = chain_hit(p, ids, r, i as usize, hv);
            if hit {
                if u >= cap {
                    proof { lemma_wout_same(*p, ids@, lo as int, r as int, s0, c0, src@, cix@, used as int); }
                    return (used, r);
                }
                src[u] = r;
                cix[u] = i;
                u = u + 1;
            }
            let nx = p.next[i as usize];
            proof {
                assert(forall|q: int| 0 <= q < u0 ==> src@[q] == sp[q] && cix@[q] == cp[q]);
                if nx != CHAIN_END {
                    assert(nx < i);
                    assert(bks[nx as int] == bks[i as int]);
                }
                assert forall|q: int| used <= q < u implies #[trigger] src@[q] == r && (cix@[q] as int) < p.m
                    && wmatch(*p, ids@, r as int, cix@[q] as int) && (nx != CHAIN_END ==> cix@[q] > nx) by {
                    if q < u0 {
                        assert(sp[q] == r && cp[q] > i);
                    }
                }
                assert forall|q1: int, q2: int| used <= q1 < q2 < u implies #[trigger] cix@[q1] > #[trigger] cix@[q2] by {
                    if q2 < u0 {
                        assert(cp[q1] > cp[q2]);
                    } else {
                        assert(cp[q1] > i);
                    }
                }
                assert forall|i2: int| 0 <= i2 < p.m && #[trigger] bks[i2] as int == bi && (nx == CHAIN_END || i2 > nx)
                    && wmatch(*p, ids@, r as int, i2) implies exists|q: int| used <= q < u && cix@[q] == i2 by {
                    if i2 > i {
                        let q = choose|q: int| used <= q < u0 && cp[q] == i2;
                        assert(cix@[q] == i2);
                    } else if i2 == i {
                        assert(hit);
                        assert(cix@[u0 as int] == i2);
                    } else {
                        assert(bks[i2] != bks[i as int]);
                    }
                }
            }
            cur = nx;
        }
        proof {
            assert forall|i: int| 0 <= i < p.m && wmatch(*p, ids@, r as int, i) implies exists|q: int| used <= q < u && cix@[q] == i by {
                assert(wpk(*p, ids@, r as int) == wkv(*p, i));
                assert(bks[i] as int == bi);
            }
            lemma_wout_same(*p, ids@, lo as int, r as int, s0, c0, src@, cix@, used as int);
            lemma_wout_row(*p, ids@, lo as int, r as int, src@, cix@, used as int, u as int);
        }
        used = u;
        r = r + 1;
    }
    (used, hi)
}


/// Appends to `s, c` the pairs of listed tuples `lo .. hi` (calling thread), probing into buffers of growing size
/// (`false`: out of rounds).
pub fn wprobe_append(p: &WProbe, ids: &Vec<Vec<u32>>, a: usize, lo: usize, hi: usize, cap0: usize, s: &mut Vec<usize>, c: &mut Vec<u32>) -> (ok: bool)
    requires
        wprobe_wf(*p, ids@),
        a <= lo <= hi <= p.cnt,
        wout_ok(*p, ids@, a as int, lo as int, old(s)@, old(c)@),
    ensures
        ok ==> wout_ok(*p, ids@, a as int, hi as int, final(s)@, final(c)@),
{
    let mut at = lo;
    let mut cap: usize = if cap0 < 1024 { 1024 } else if cap0 > 0x1000_0000 { 0x1000_0000 } else { cap0 };
    let mut fuel: usize = 64;
    while at < hi && fuel > 0
        invariant
            wprobe_wf(*p, ids@),
            a <= lo <= at <= hi,
            hi <= p.cnt,
            1024 <= cap <= 0x1000_0000,
            wout_ok(*p, ids@, a as int, at as int, s@, c@),
        decreases fuel,
    {
        let mut bs: Vec<usize> = vec![0usize; cap];
        let mut bc: Vec<u32> = vec![0u32; cap];
        let (used, stop) = wprobe_rows(p, ids, at, hi, &mut bs, &mut bc);
        let ghost s1 = s@;
        let ghost c1 = c@;
        let ghost bsv = bs@;
        let ghost bcv = bc@;
        take_usize(s, bs, used);
        take_u32(c, bc, used);
        proof {
            lemma_wout_concat(*p, ids@, a as int, at as int, stop as int, s1, c1, bsv, bcv, used as int);
        }
        at = stop;
        if cap < 0x0800_0000 {
            cap = cap * 2;
        }
        fuel = fuel - 1;
    }
    at == hi
}


pub fn wkey_buckets(bkeys: &Vec<Vec<i128>>, m: usize, bmask: u64) -> (res: (Vec<u32>, Vec<u64>))
    requires
        bmask < 0x4000_0000,
        forall|k: int| 0 <= k < bkeys@.len() ==> (#[trigger] bkeys@[k])@.len() == m,
    ensures
        res.0@.len() == m,
        res.1@.len() == m,
        forall|i: int| 0 <= i < m ==> #[trigger] res.1@[i] == whash(Seq::new(bkeys@.len() as nat, |k: int| bkeys@[k]@[i])),
        forall|i: int| 0 <= i < m ==> #[trigger] res.0@[i] == hbucket(whash(Seq::new(bkeys@.len() as nat, |k: int| bkeys@[k]@[i])), bmask),
        forall|i: int| 0 <= i < m ==> (#[trigger] res.0@[i]) as int <= bmask,
{
    let nk = bkeys.len();
    let mut bk: Vec<u32> = Vec::with_capacity(m);
    let mut bh: Vec<u64> = Vec::with_capacity(m);
    let mut i: usize = 0;
    while i < m
        invariant
            nk == bkeys@.len(),
            bmask < 0x4000_0000,
            forall|k: int| 0 <= k < bkeys@.len() ==> (#[trigger] bkeys@[k])@.len() == m,
            i <= m,
            bk@.len() == i,
            bh@.len() == i,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] bh@[i2] == whash(Seq::new(bkeys@.len() as nat, |k: int| bkeys@[k]@[i2])),
            forall|i2: int| 0 <= i2 < i ==> #[trigger] bk@[i2] == hbucket(whash(Seq::new(bkeys@.len() as nat, |k: int| bkeys@[k]@[i2])), bmask),
            forall|i2: int| 0 <= i2 < i ==> (#[trigger] bk@[i2]) as int <= bmask,
        decreases m - i,
    {
        let ghost s = Seq::new(nk as nat, |k: int| bkeys@[k]@[i as int]);
        let mut h: u64 = HSEED;
        let mut k: usize = 0;
        proof { assert(s.subrange(0, 0) =~= Seq::<i128>::empty()); }
        while k < nk
            invariant
                nk == bkeys@.len(),
                forall|k: int| 0 <= k < bkeys@.len() ==> (#[trigger] bkeys@[k])@.len() == m,
                i < m,
                k <= nk,
                s == Seq::new(nk as nat, |k: int| bkeys@[k]@[i as int]),
                h == whash(s.subrange(0, k as int)),
            decreases nk - k,
        {
            let v = bkeys[k][i];
            proof {
                assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k as int));
                assert(s.subrange(0, k + 1).last() == v);
            }
            h = mix_exec(h, v as u64);
            k = k + 1;
        }
        proof { assert(s.subrange(0, nk as int) =~= s); }
        let b = bucket_of(h, bmask);
        bk.push(b);
        bh.push(h);
        i = i + 1;
    }
    (bk, bh)
}

pub proof fn lemma_wout_empty(p: WProbe, ids: Seq<Vec<u32>>, a: int, s: Seq<usize>, c: Seq<u32>)
    requires s.len() == 0, c.len() == 0,
    ensures wout_ok(p, ids, a, a, s, c),
{
}

/// One worker task: the pairs of listed tuples `lo .. hi`, into the preallocated buffers `src, cix`.
pub struct WProbeTask {
    pub p: Arc<WProbe>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub src: Vec<usize>,
    pub cix: Vec<u32>,
}

impl WorkerTask for WProbeTask {
    type Output = (Vec<usize>, Vec<u32>, usize, usize);

    open spec fn pre(&self) -> bool {
        &&& wprobe_wf(*self.p, (*self.ids)@)
        &&& self.lo <= self.hi <= (*self.p).cnt
        &&& self.src@.len() == self.cix@.len()
    }

    open spec fn post(&self, o: (Vec<usize>, Vec<u32>, usize, usize)) -> bool {
        &&& self.lo <= o.3 <= self.hi
        &&& wout_pre(*self.p, (*self.ids)@, self.lo as int, o.3 as int, o.0@, o.1@, o.2 as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: (Vec<usize>, Vec<u32>, usize, usize)) {
        let WProbeTask { p, ids, lo, hi, src, cix } = self;
        let mut src = src;
        let mut cix = cix;
        let pr: &WProbe = &*p;
        let ir: &Vec<Vec<u32>> = &*ids;
        let (used, stop) = wprobe_rows(pr, ir, lo, hi, &mut src, &mut cix);
        (src, cix, used, stop)
    }
}


pub proof fn lemma_wpiece_push(p: WProbe, ids: Seq<Vec<u32>>, a: int, b: int, d: int, ps: Seq<Piece>, pc: Piece)
    requires
        a <= b <= d <= p.cnt,
        wout_ok(p, ids, a, b, pcs_s(ps), pcs_w(ps)),
        pieces_ok(ps),
        pieces_slt(ps, p.cnt as int),
        pieces_wlt(ps, p.m as int),
        wout_pre(p, ids, b, d, pc.src@, pc.w@, pc.used as int),
    ensures
        wout_ok(p, ids, a, d, pcs_s(ps.push(pc)), pcs_w(ps.push(pc))),
        pieces_ok(ps.push(pc)),
        pieces_slt(ps.push(pc), p.cnt as int),
        pieces_wlt(ps.push(pc), p.m as int),
{
    let ps2 = ps.push(pc);
    lemma_pcs_push(ps, pc);
    lemma_wout_concat(p, ids, a, b, d, pcs_s(ps), pcs_w(ps), pc.src@, pc.w@, pc.used as int);
    assert forall|q: int| 0 <= q < ps2.len() implies (#[trigger] ps2[q]).used <= ps2[q].src@.len() && ps2[q].used <= ps2[q].w@.len() by {
        if q < ps.len() { assert(ps2[q] == ps[q]); }
    }
    assert forall|q: int, u: int| 0 <= q < ps2.len() && 0 <= u < ps2[q].used implies (#[trigger] ps2[q].src@[u] as int) < p.cnt by {
        if q < ps.len() { assert(ps2[q] == ps[q]); } else { assert(ps2[q] == pc); }
    }
    assert forall|q: int, u: int| 0 <= q < ps2.len() && 0 <= u < ps2[q].used implies (#[trigger] ps2[q].w@[u] as int) < p.m by {
        if q < ps.len() {
            assert(ps2[q] == ps[q]);
        } else {
            assert(ps2[q] == pc);
            assert(b <= pc.src@[u] < d);
        }
    }
}


/// The key pairs of every listed tuple as pieces: on `nt` worker tasks over contiguous chunks of the list (a chunk
/// whose buffers fill up is finished on the calling thread as one more piece), or on the calling thread (`nt == 1`).
pub fn w_probe_pieces(p: Arc<WProbe>, ids: Arc<Vec<Vec<u32>>>, nt: usize, est: usize, dispatch: &mut Dispatch)
    -> (r: Option<Vec<Piece>>)
    requires
        wprobe_wf(*p, (*ids)@),
        1 <= nt <= MAX_WORKERS,
        nt == 1 || nt <= (*p).cnt,
    ensures
        r matches Some(ps) ==> wout_ok(*p, (*ids)@, 0, (*p).cnt as int, pcs_s(ps@), pcs_w(ps@))
            && pieces_ok(ps@) && pieces_slt(ps@, (*p).cnt as int) && pieces_wlt(ps@, (*p).m as int),
{
    let ghost ig = (*ids)@;
    let pr: &WProbe = &*p;
    let ir: &Vec<Vec<u32>> = &*ids;
    let cnt = pr.cnt;
    let mut ps: Vec<Piece> = Vec::new();
    proof { lemma_wout_empty(*pr, ig, 0, pcs_s(ps@), pcs_w(ps@)); }
    if nt == 1 {
        let mut s: Vec<usize> = Vec::new();
        let mut c: Vec<u32> = Vec::new();
        let cap = chunk_cap(cnt, est);
        proof { lemma_wout_empty(*pr, ig, 0, s@, c@); }
        if !wprobe_append(pr, ir, 0, 0, cnt, cap, &mut s, &mut c) {
            return None;
        }
        let used = s.len();
        let pc = Piece { src: s, w: c, used };
        proof { lemma_wpiece_push(*pr, ig, 0, 0, cnt as int, ps@, pc); }
        ps.push(pc);
        return Some(ps);
    }
    let size = cnt / nt;
    proof {
        assert(size * nt <= cnt) by (nonlinear_arith) requires size == cnt / nt, nt >= 1, cnt >= 0;
    }
    let mut tasks: Vec<WProbeTask> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            nt <= MAX_WORKERS,
            size * nt <= cnt,
            (*ids)@ == ig,
            cnt == (*p).cnt,
            wprobe_wf(*p, ig),
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& *tasks@[q].p == *p
                &&& (*tasks@[q].ids)@ == ig
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, cnt as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, cnt as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, cnt as int);
            assert(i * size <= cnt) by (nonlinear_arith) requires i < nt, size * nt <= cnt, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= cnt) by (nonlinear_arith) requires i + 1 < nt, size * nt <= cnt, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { cnt } else { lo + size };
        proof {
            assert(lo as int == chunk_lo(i as int, size as int, nt as int, cnt as int));
            assert(hi as int == chunk_lo(i + 1, size as int, nt as int, cnt as int));
        }
        let cap = chunk_cap(hi - lo, est);
        let src: Vec<usize> = crate::agent::joins::fact_last_join::zv_usize(cap);
        let cix: Vec<u32> = crate::agent::support::zeroed_buffers::zv_u32(cap);
        let task = WProbeTask { p: p.clone(), ids: ids.clone(), lo, hi, src, cix };
        proof {
            assert(*task.p == *p);
            assert((*task.ids)@ == ig);
            assert(task.pre());
        }
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs0 = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let ghost ov = outs0@;
    let mut outs = outs0;
    proof {
        assert(0 * size == 0) by (nonlinear_arith);
    }
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            size * nt <= cnt,
            *pr == *p,
            ir@ == ig,
            cnt == (*p).cnt,
            wprobe_wf(*p, ig),
            ov.len() == nt,
            ts.len() == nt,
            outs@ == ov.subrange(q as int, nt as int),
            forall|j: int| 0 <= j < nt ==> (#[trigger] ts[j]).post(ov[j]) && *ts[j].p == *p && (*ts[j].ids)@ == ig
                && ts[j].lo == chunk_lo(j, size as int, nt as int, cnt as int)
                && ts[j].hi == chunk_lo(j + 1, size as int, nt as int, cnt as int),
            0 <= chunk_lo(q as int, size as int, nt as int, cnt as int) <= cnt,
            wout_ok(*p, ig, 0, chunk_lo(q as int, size as int, nt as int, cnt as int), pcs_s(ps@), pcs_w(ps@)),
            pieces_ok(ps@),
            pieces_slt(ps@, cnt as int),
            pieces_wlt(ps@, (*p).m as int),
        decreases nt - q,
    {
        proof {
            assert(ts[q as int].post(ov[q as int]));
            lemma_cbnd(q as int, size as int, nt as int, cnt as int);
        }
        let o = outs.remove(0);
        proof {
            assert(o == ov[q as int]);
            assert(outs@ =~= ov.subrange(q + 1, nt as int));
        }
        let lo = q * size;
        proof {
            assert(q * size <= cnt) by (nonlinear_arith) requires q < nt, size * nt <= cnt, size >= 0;
            assert(lo as int == chunk_lo(q as int, size as int, nt as int, cnt as int));
            assert((q + 1) * size == q * size + size) by (nonlinear_arith);
            if q + 1 < nt {
                assert((q + 1) * size <= cnt) by (nonlinear_arith) requires q + 1 < nt, size * nt <= cnt, size >= 0;
            }
        }
        let hi = if q + 1 == nt { cnt } else { lo + size };
        proof {
            assert((q + 1) * size == q * size + size) by (nonlinear_arith);
            assert(hi as int == chunk_lo(q + 1, size as int, nt as int, cnt as int));
        }
        let (src, cix, used, stop) = o;
        let pc = Piece { src, w: cix, used };
        proof { lemma_wpiece_push(*pr, ig, 0, lo as int, stop as int, ps@, pc); }
        ps.push(pc);
        if stop < hi {
            let mut s2: Vec<usize> = Vec::new();
            let mut c2: Vec<u32> = Vec::new();
            let cap = chunk_cap(hi - stop, 2);
            proof { lemma_wout_empty(*pr, ig, stop as int, s2@, c2@); }
            if !wprobe_append(pr, ir, stop, stop, hi, cap, &mut s2, &mut c2) {
                return None;
            }
            let u2 = s2.len();
            let pc2 = Piece { src: s2, w: c2, used: u2 };
            proof { lemma_wpiece_push(*pr, ig, 0, stop as int, hi as int, ps@, pc2); }
            ps.push(pc2);
        }
        q = q + 1;
    }
    proof {
        assert(chunk_lo(nt as int, size as int, nt as int, cnt as int) == cnt);
    }
    Some(ps)
}

} // verus!
