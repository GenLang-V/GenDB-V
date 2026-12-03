//! A set of `i64` keys (`KeyBits`) with a cheap coarse filter, chosen from the keys themselves (`build_keybits`):
//!
//! - dense: when the keys' span `[kmin, kmax]` needs at most `dlim` bits (the caller allows 64 bits per row of the
//!   keys' table), an exact bitmap over `v - kmin` plus a coarse bitmap with one bit per `2^cs` keys, `cs` the
//!   smallest shift that keeps it within 2^22 bits (512 KB, so it stays in a core's cache while lineitem streams; a
//!   small span gets an exact coarse bitmap);
//! - hashed: otherwise (sparse or far-apart keys), a coarse bitmap of about 16 bits per key indexed by a hash of the
//!   key (a superset filter), and an exact group index over the keys (`common::hidx`) by another hash.
//!
//!   When some group holds more than `GROUP_MAX` keys (keys that the fixed multiplier spreads badly, such as
//!   multiples of a constant chosen against it), the exact test takes a sorted order of the keys and a binary search
//!   instead (`common::pairsort`), so no key set makes a lookup cost more than O(log n).
//!
//! `coarse_hit` passes every key (`kb_ok`), so a failed coarse test rejects; the exact test (`kb_exact`) decides.
use vstd::prelude::*;
use crate::agent::common::bitset::*;
use crate::agent::common::hidx::*;
use crate::agent::common::pairsort::{porder_ok, pair_sort, pair_find};

verus! {

pub open spec fn ints(s: Seq<i64>) -> Seq<int> { s.map_values(|k: i64| k as int) }

/// Hash multipliers of the coarse filter and of the groups (odd).
pub const MIX_C: u64 = 0xD6E8_FEB8_6659_FD93;
pub const MIX_G: u64 = 0x9E37_79B9_7F4A_7C15;

/// The 32-bit hash of `v` by multiplier `m`, masked.
pub open spec fn hmask(v: i64, m: u64, mask: u64) -> u64 { ((v as u64).wrapping_mul(m) >> 32u64) & mask }

pub fn hmask_exec(v: i64, m: u64, mask: u64) -> (r: u64)
    ensures r == hmask(v, m, mask), r <= mask,
    no_unwind
{
    let r = ((v as u64).wrapping_mul(m) >> 32u64) & mask;
    assert(r <= mask) by (bit_vector) requires r == ((v as u64).wrapping_mul(m) >> 32u64) & mask;
    r
}

pub struct KeyBits {
    pub dense: bool,
    pub base: i64,
    pub span: u64,
    pub cs: u64,
    pub bits: Vec<u64>,
    pub nw: usize,
    pub coarse: Vec<u64>,
    pub ncw: usize,
    pub cmask: u64,
    pub hkeys: Vec<i64>,
    pub hg: Vec<u32>,
    pub hx: Hidx,
    pub gmask: u64,
    pub sorted: bool,
    pub ord: Vec<u32>,
    pub cmul: u64,
    pub gmul: u64,
}

/// Multiplier pairs (coarse, group) a hashed set tries in turn; the next pair is taken when the keys collide under one
/// (a group above `GROUP_MAX` keys, or coarse bits for fewer than half of the keys). Keys chosen against one pair are
/// spread by the others; only small sets can collide under all of them, and those take the sorted order.
pub open spec fn mul_pair(a: int) -> (u64, u64) {
    if a == 0 { (MIX_C, MIX_G) } else if a == 1 { (0xBF58_476D_1CE4_E5B9u64, 0x94D0_49BB_1331_11EBu64) }
    else { (0xFF51_AFD7_ED55_8CCDu64, 0xC4CE_B9FE_1A85_EC53u64) }
}

pub fn mul_pair_exec(a: usize) -> (r: (u64, u64))
    ensures r == mul_pair(a as int),
{
    if a == 0 { (MIX_C, MIX_G) } else if a == 1 { (0xBF58_476D_1CE4_E5B9u64, 0x94D0_49BB_1331_11EBu64) }
    else { (0xFF51_AFD7_ED55_8CCDu64, 0xC4CE_B9FE_1A85_EC53u64) }
}

/// The most keys of one hash group before a hashed set takes its sorted order instead.
pub const GROUP_MAX: u32 = 24;

/// `v` lies in the dense span.
pub open spec fn in_span(kb: KeyBits, v: int) -> bool { kb.base as int <= v < kb.base as int + kb.span as int }

/// The coarse bit of `v`.
pub open spec fn cidx(kb: KeyBits, v: int) -> int {
    if kb.dense {
        if in_span(kb, v) { (((v - kb.base as int) as u64) >> kb.cs) as int } else { 0 }
    } else {
        hmask(v as i64, kb.cmul, kb.cmask) as int
    }
}

/// `v` passes the coarse filter.
pub open spec fn coarse_hit(kb: KeyBits, v: int) -> bool { wbit(kb.coarse@, cidx(kb, v)) }

/// The shape the tests rely on.
pub open spec fn kb_wf(kb: KeyBits) -> bool {
    &&& kb.bits@.len() == kb.nw && kb.coarse@.len() == kb.ncw
    &&& kb.dense ==> kb.span as int == 64 * kb.nw && kb.nw <= 0x0400_0000 && kb.cs < 64
    &&& !kb.dense ==> hidx_ok(kb.hx, kb.hg@, kb.hkeys@.len() as int) && kb.gmask < 0x1_0000_0000 && kb.hx.ng == kb.gmask + 1
        && forall|i: int| 0 <= i < kb.hkeys@.len() ==> #[trigger] kb.hg@[i] as int == hmask(kb.hkeys@[i], kb.gmul, kb.gmask) as int
    &&& !kb.dense && kb.sorted ==> porder_ok(kb.hkeys@, kb.hkeys@, kb.hkeys@.len() as int, kb.ord@)
}

/// `kb` is the set `keys`.
pub open spec fn kb_ok(kb: KeyBits, keys: Seq<int>) -> bool {
    &&& kb_wf(kb)
    &&& kb.dense ==> forall|v: int| #[trigger] keys.contains(v) == (in_span(kb, v) && wbit(kb.bits@, v - kb.base as int))
    &&& !kb.dense ==> ints(kb.hkeys@) == keys
    &&& forall|v: int| #[trigger] keys.contains(v) ==> coarse_hit(kb, v)
}

pub fn zero_words(n: usize) -> (v: Vec<u64>)
    ensures v@.len() == n, forall|u: int| !#[trigger] wbit(v@, u),
{
    let v = vec![0u64; n];
    proof {
        assert forall|u: int| !#[trigger] wbit(v@, u) by {
            if 0 <= u && u / 64 < n {
                assert(vstd::pervasive::cloned(0u64, v@[u / 64]));
                lemma_bit_zero((u % 64) as u64);
            }
        }
    }
    v
}

/// One key more in a list's set.
pub proof fn lemma_contains_push(ks: Seq<int>, x: int, w: int)
    requires 0 <= x < ks.len(),
    ensures ks.subrange(0, x + 1).contains(w) == (ks.subrange(0, x).contains(w) || w == ks[x]),
{
    let pre = ks.subrange(0, x);
    let post = ks.subrange(0, x + 1);
    assert(post =~= pre.push(ks[x]));
    if pre.contains(w) {
        let t = choose|t: int| 0 <= t < pre.len() && pre[t] == w;
        assert(post[t] == w);
    }
    if post.contains(w) && w != ks[x] {
        let t = choose|t: int| 0 <= t < post.len() && post[t] == w;
        assert(t < pre.len());
        assert(pre[t] == w);
    }
    if w == ks[x] {
        assert(post[x] == w);
    }
}

/// The smallest power of two at least `n` (at least `lo`), when below 2^32.
fn pow2_at_least(n: usize, lo: u64) -> (r: Option<u64>)
    requires 1 <= lo <= 64,
    ensures r matches Some(p) ==> p >= n && p >= lo && p < 0x4000_0000 && p >= 1,
{
    let mut p: u64 = 1;
    while p < lo || (p as u128) < (n as u128)
        invariant 1 <= p < 0x4000_0000,
        decreases 0x4000_0000 - p,
    {
        if p >= 0x2000_0000 {
            return None;
        }
        p = p * 2;
    }
    Some(p)
}

/// The set of `keys`: dense when the span needs at most `dlim` bits (and fits 2^32 bits), else hashed. `None` only
/// when an index size would not fit.
pub fn build_keybits(keys: &Vec<i64>, dlim: u64) -> (r: Option<KeyBits>)
    ensures r matches Some(kb) ==> kb_ok(kb, ints(keys@)),
{
    let ghost ks = ints(keys@);
    let n = keys.len();
    let mut kmin: i64 = if n > 0 { keys[0] } else { 0 };
    let mut kmax: i64 = kmin;
    let mut x: usize = 0;
    while x < n
        invariant
            n == keys@.len(), x <= n, kmin <= kmax,
            forall|y: int| 0 <= y < x ==> kmin <= #[trigger] keys@[y] <= kmax,
        decreases n - x,
    {
        let v = keys[x];
        if v < kmin { kmin = v; }
        if v > kmax { kmax = v; }
        x = x + 1;
    }
    let span_i: i128 = (kmax as i128) - (kmin as i128) + 1;
    if span_i <= dlim as i128 && span_i <= 0xFFFF_FF00 {
        build_dense(keys, kmin, kmax)
    } else {
        build_hashed(keys)
    }
}

fn build_dense(keys: &Vec<i64>, kmin: i64, kmax: i64) -> (r: Option<KeyBits>)
    requires
        kmin <= kmax, (kmax as int) - (kmin as int) + 1 <= 0xFFFF_FF00,
        forall|y: int| 0 <= y < keys@.len() ==> kmin <= #[trigger] keys@[y] <= kmax,
    ensures r matches Some(kb) ==> kb_ok(kb, ints(keys@)),
{
    let ghost ks = ints(keys@);
    let n = keys.len();
    let d = (kmax as i128 - kmin as i128) as u64;
    let nw = (d / 64 + 1) as usize;
    let mut cs: u64 = 0;
    while cs < 40 && (d >> cs) >= 0x40_0000
        invariant cs <= 40,
        decreases 40 - cs,
    {
        cs = cs + 1;
    }
    let dc = d >> cs;
    proof { assert(dc <= d) by (bit_vector) requires dc == d >> cs; }
    let ncw = (dc / 64 + 1) as usize;
    let mut bits = zero_words(nw);
    // an exact coarse bitmap (shift 0) is the bitmap itself: copied once after the keys, not set per key
    let mut coarse = zero_words(if cs == 0 { 0 } else { ncw });
    let ghost base = kmin as int;
    let mut x: usize = 0;
    while x < n
        invariant
            n == keys@.len(), x <= n, ks == ints(keys@), kmin <= kmax, d as int == kmax - kmin, nw == d / 64 + 1,
            cs <= 40, ncw as int == (d >> cs) / 64 + 1,
            d <= 0xFFFF_FF00, base == kmin as int,
            forall|y: int| 0 <= y < n ==> kmin <= #[trigger] keys@[y] <= kmax,
            bits@.len() == nw, cs > 0 ==> coarse@.len() == ncw,
            forall|w: int| #[trigger] wbit(bits@, w) == ks.subrange(0, x as int).contains(w + base),
            cs > 0 ==> forall|w: int| #[trigger] wbit(bits@, w) ==> wbit(coarse@, ((w as u64) >> cs) as int),
        decreases n - x,
    {
        let v = keys[x];
        let u = key_off(v, kmin);
        proof {
            assert(0 <= v - kmin <= d);
            lemma_word_pos(u);
        }
        let ghost before = bits@;
        let ghost cbefore = coarse@;
        wbit_set(&mut bits, u);
        let c = u >> cs;
        proof {
            assert(u <= d);
            assert(c <= (d >> cs)) by (bit_vector) requires c == u >> cs, u <= d;
            assert((c as int) / 64 < ncw);
        }
        if cs > 0 {
            wbit_set(&mut coarse, c);
        }
        proof {
            assert(ks[x as int] == v as int);
            assert forall|w: int| #[trigger] wbit(bits@, w) == ks.subrange(0, x as int + 1).contains(w + base) by {
                lemma_contains_push(ks, x as int, w + base);
            }
            if cs > 0 {
                assert forall|w: int| #[trigger] wbit(bits@, w) implies wbit(coarse@, ((w as u64) >> cs) as int) by {
                    if w != u as int {
                        assert(wbit(before, w));
                        assert(wbit(cbefore, ((w as u64) >> cs) as int));
                    }
                }
            }
        }
        x = x + 1;
    }
    if cs == 0 {
        coarse = bits.clone();
        proof {
            assert(coarse@ == bits@);
            assert(d >> 0u64 == d) by (bit_vector);
            assert forall|w: int| #[trigger] wbit(bits@, w) implies wbit(coarse@, ((w as u64) >> cs) as int) by {
                let wu = w as u64;
                assert(wu >> 0u64 == wu) by (bit_vector);
                assert(0 <= w && w / 64 < nw);
                assert((w as u64) as int == w);
            }
        }
    }
    let span = (nw as u64) * 64;
    let kb = KeyBits {
        dense: true, base: kmin, span, cs, bits, nw, coarse, ncw, cmask: 0,
        hkeys: Vec::new(), hg: Vec::new(), hx: Hidx { perm: Vec::new(), start: Vec::new(), fill: Vec::new(), ng: 0 }, gmask: 0,
        sorted: false, ord: Vec::new(), cmul: MIX_C, gmul: MIX_G,
    };
    proof {
        assert(ks.subrange(0, n as int) =~= ks);
        assert forall|v: int| #[trigger] ks.contains(v) == (in_span(kb, v) && wbit(kb.bits@, v - kb.base as int)) by {
            if ks.contains(v) {
                let t = choose|t: int| 0 <= t < ks.len() && ks[t] == v;
                assert(kmin <= keys@[t] <= kmax);
            }
            assert(wbit(bits@, v - base) == ks.contains(v - base + base));
        }
        assert forall|v: int| #[trigger] ks.contains(v) implies coarse_hit(kb, v) by {
            assert(wbit(bits@, v - base));
        }
    }
    Some(kb)
}

/// One try of a hashed set with the multipliers `cmul` (coarse bits) and `gmul` (groups), and whether the keys
/// collide under them (`bad`: some group above `GROUP_MAX` keys, or fewer distinct coarse bits than half the keys).
fn build_hashed_with(keys: &Vec<i64>, cmul: u64, gmul: u64) -> (r: Option<(KeyBits, bool)>)
    ensures r matches Some((kb, _)) ==> kb_ok(kb, ints(keys@)) && !kb.dense && !kb.sorted,
{
    let ghost ks = ints(keys@);
    let n = keys.len();
    if n >= 0x1000_0000 {
        return None;
    }
    let g = match pow2_at_least(n, 1) { Some(p) => p, None => { return None; } };
    let gmask = g - 1;
    let cb = match pow2_at_least(16 * n, 64) { Some(p) => p, None => { return None; } };
    let cmask = cb - 1;
    let ncw = (cb / 64 + 1) as usize;
    let mut coarse = zero_words(ncw);
    let mut hkeys: Vec<i64> = Vec::with_capacity(n);
    let mut hg: Vec<u32> = Vec::with_capacity(n);
    let mut cbits: usize = 0;
    let mut x: usize = 0;
    while x < n
        invariant
            n == keys@.len(), n < 0x1000_0000, x <= n, ks == ints(keys@), gmask == g - 1, g < 0x4000_0000, 1 <= g,
            cmask == cb - 1, cb >= 64, cb < 0x1_0000_0000, ncw as int == cb / 64 + 1, coarse@.len() == ncw,
            hkeys@ == keys@.subrange(0, x as int), hg@.len() == x, cbits <= x,
            forall|i: int| 0 <= i < x ==> #[trigger] hg@[i] as int == hmask(hkeys@[i], gmul, gmask) as int && hg@[i] < g,
            forall|w: int| #[trigger] ks.subrange(0, x as int).contains(w) ==> wbit(coarse@, hmask(w as i64, cmul, cmask) as int),
        decreases n - x,
    {
        let v = keys[x];
        let ci = hmask_exec(v, cmul, cmask);
        proof { assert(ci <= cmask); assert((ci as int) / 64 < ncw); }
        let ghost cbefore = coarse@;
        if !wbit_test(&coarse, ncw, ci) {
            cbits = cbits + 1;
        }
        wbit_set(&mut coarse, ci);
        let gi = hmask_exec(v, gmul, gmask);
        hkeys.push(v);
        hg.push(gi as u32);
        proof {
            assert(hkeys@ =~= keys@.subrange(0, x as int + 1));
            assert(ks[x as int] == v as int);
            assert forall|w: int| #[trigger] ks.subrange(0, x as int + 1).contains(w) implies wbit(coarse@, hmask(w as i64, cmul, cmask) as int) by {
                lemma_contains_push(ks, x as int, w);
                if w != v as int {
                    assert(wbit(cbefore, hmask(w as i64, cmul, cmask) as int));
                }
            }
        }
        x = x + 1;
    }
    let hx = match build_hidx(&hg, n, g as usize) { Some(h) => h, None => { return None; } };
    let bad = hidx_long(&hx, GROUP_MAX) || cbits < n / 2;
    let kb = KeyBits {
        dense: false, base: 0, span: 0, cs: 0, bits: Vec::new(), nw: 0, coarse, ncw, cmask, hkeys, hg, hx, gmask,
        sorted: false, ord: Vec::new(), cmul, gmul,
    };
    proof {
        assert(ks.subrange(0, n as int) =~= ks);
        assert(keys@.subrange(0, n as int) =~= keys@);
        assert(ints(kb.hkeys@) =~= ks);
        assert forall|v: int| #[trigger] ks.contains(v) implies coarse_hit(kb, v) by {
            let t = choose|t: int| 0 <= t < ks.len() && ks[t] == v;
            assert((v as i64) as int == v);
        }
    }
    Some((kb, bad))
}

/// The unsigned pattern of `v`: `v`, or `v + 2^64` for a negative `v`.
pub proof fn lemma_u64_of(v: i64)
    ensures (v as u64) as int == if v >= 0 { v as int } else { v as int + 0x1_0000_0000_0000_0000 },
{
    if v < 0 {
        let w: i64 = (-(v + 1)) as i64;
        assert((v as u64) == 0xFFFF_FFFF_FFFF_FFFFu64 - (w as u64)) by (bit_vector) requires w == -(v + 1), v < 0i64;
        assert((w as u64) as int == w as int);
    }
}

/// Whether a sample of the keys already collides under the multipliers `cmul`, `gmul`: of up to 1024 evenly spaced
/// keys, more than 32 share one of 1024 cells of either hash (the low bits of the hashes the set indexes by; a good
/// spread puts about one key in each). A hint only: it lets `build_hashed` skip a full try that would fail.
pub fn sample_bad(keys: &Vec<i64>, cmul: u64, gmul: u64) -> bool {
    let n = keys.len();
    if n < 4096 {
        return false;
    }
    let ns: usize = 1024;
    let step = n / ns;
    proof {
        assert(step >= 1) by (nonlinear_arith) requires step == n / ns, ns == 1024, n >= 4096;
        assert(step * ns <= n) by (nonlinear_arith) requires step == n / ns, ns == 1024;
    }
    let mut cc: Vec<u32> = vec![0u32; 1024];
    let mut gc: Vec<u32> = vec![0u32; 1024];
    let mut t: usize = 0;
    while t < ns
        invariant
            n == keys@.len(), ns == 1024, step >= 1, step * ns <= n, t <= ns, cc@.len() == 1024, gc@.len() == 1024,
            forall|u: int| 0 <= u < 1024 ==> #[trigger] cc@[u] <= t,
            forall|u: int| 0 <= u < 1024 ==> #[trigger] gc@[u] <= t,
        decreases ns - t,
    {
        proof {
            assert(t * step < n) by (nonlinear_arith) requires t < ns, step * ns <= n, step >= 1;
        }
        let v = keys[t * step];
        let c = hmask_exec(v, cmul, 1023) as usize;
        let g = hmask_exec(v, gmul, 1023) as usize;
        let x = cc[c] + 1;
        cc.set(c, x);
        let y = gc[g] + 1;
        gc.set(g, y);
        if x > 32 || y > 32 {
            return true;
        }
        t = t + 1;
    }
    false
}

/// A hashed set of `keys`: the first multiplier pair under which the keys do not collide; when they collide under
/// every pair, the last try with the keys' sorted order for the exact test (`pair_sort`, O(log n) per lookup).
pub fn build_hashed(keys: &Vec<i64>) -> (r: Option<KeyBits>)
    ensures r matches Some(kb) ==> kb_ok(kb, ints(keys@)) && !kb.dense,
{
    let mut a: usize = 0;
    loop
        invariant a <= 2,
        decreases 2 - a,
    {
        let (cm, gm) = mul_pair_exec(a);
        if a < 2 && sample_bad(keys, cm, gm) {
            a = a + 1;
            continue;
        }
        let (kb, bad) = match build_hashed_with(keys, cm, gm) { Some(x) => x, None => { return None; } };
        if !bad {
            return Some(kb);
        }
        if a == 2 {
            let n = kb.hkeys.len();
            let ord = match pair_sort(&kb.hkeys, &kb.hkeys, n) { Some(o) => o, None => { return None; } };
            let KeyBits { dense, base, span, cs, bits, nw, coarse, ncw, cmask, hkeys, hg, hx, gmask, sorted, ord: _o, cmul, gmul } = kb;
            let kb2 = KeyBits { dense, base, span, cs, bits, nw, coarse, ncw, cmask, hkeys, hg, hx, gmask, sorted: true, ord, cmul, gmul };
            return Some(kb2);
        }
        a = a + 1;
    }
}

/// `v - base` as an unsigned offset when `v >= base`, without 128-bit arithmetic or a branch: the difference of the
/// two's-complement patterns, modulo 2^64, is `v - base`, which lies in `[0, 2^64)`.
#[inline(always)]
pub fn key_off(v: i64, base: i64) -> (r: u64)
    ensures v >= base ==> r as int == v as int - base as int,
    no_unwind
{
    proof {
        lemma_u64_of(v);
        lemma_u64_of(base);
    }
    (v as u64).wrapping_sub(base as u64)
}

/// Whether `v` passes the coarse filter (`no_unwind`).
#[inline(always)]
pub fn kb_coarse(kb: &KeyBits, v: i64) -> (r: bool)
    requires kb_wf(*kb),
    ensures r == coarse_hit(*kb, v as int),
    no_unwind
{
    if kb.dense {
        let d = key_off(v, kb.base);
        let u: u64 = if v >= kb.base && d < kb.span { d } else { 0 };
        let c = u >> kb.cs;
        proof {
            let cs = kb.cs;
            assert(0u64 >> cs == 0u64) by (bit_vector);
        }
        wbit_test(&kb.coarse, kb.ncw, c)
    } else {
        let c = hmask_exec(v, kb.cmul, kb.cmask);
        wbit_test(&kb.coarse, kb.ncw, c)
    }
}

/// Whether `v` is one of the keys, by the exact structure alone (`no_unwind`).
#[inline(always)]
pub fn kb_exact(kb: &KeyBits, v: i64, Ghost(keys): Ghost<Seq<int>>) -> (r: bool)
    requires kb_ok(*kb, keys),
    ensures r == keys.contains(v as int),
    no_unwind
{
    if kb.dense {
        let d = key_off(v, kb.base);
        if v >= kb.base && d < kb.span {
            wbit_test(&kb.bits, kb.nw, d)
        } else {
            proof { assert(!in_span(*kb, v as int)); }
            false
        }
    } else if kb.sorted {
        let ghost hk = kb.hkeys@;
        let r = pair_find(&kb.hkeys, &kb.hkeys, kb.hkeys.len(), &kb.ord, v, v);
        proof {
            assert(keys == ints(hk));
            match r {
                Some(i) => { assert(keys[i as int] == v as int); },
                None => {
                    if keys.contains(v as int) {
                        let i = choose|i: int| 0 <= i < keys.len() && keys[i] == v as int;
                        assert(hk[i] == v);
                    }
                },
            }
        }
        r.is_some()
    } else {
        let ghost hk = kb.hkeys@;
        let ghost gs = kb.hg@;
        let ghost nk = hk.len() as int;
        let g = hmask_exec(v, kb.gmul, kb.gmask) as usize;
        proof { assert(grp_ok(kb.hx.perm@, kb.hx.start@, kb.hx.fill@, gs, nk, g as int)); }
        let mut j = kb.hx.start[g] as usize;
        let e = kb.hx.fill[g] as usize;
        while j < e
            invariant
                kb_ok(*kb, keys), !kb.dense, hk == kb.hkeys@, gs == kb.hg@, nk == hk.len(), g as int == hmask(v, kb.gmul, kb.gmask) as int,
                g < kb.hx.ng, grp_ok(kb.hx.perm@, kb.hx.start@, kb.hx.fill@, gs, nk, g as int),
                kb.hx.start@[g as int] <= j, e == kb.hx.fill@[g as int],
                forall|t: int| kb.hx.start@[g as int] <= t < j ==> hk[#[trigger] kb.hx.perm@[t] as int] != v,
            decreases e - j,
        {
            let i = kb.hx.perm[j] as usize;
            if kb.hkeys[i] == v {
                proof {
                    assert(keys == ints(hk));
                    assert(0 <= i < ints(hk).len());
                    assert(keys[i as int] == v as int);
                }
                return true;
            }
            j = j + 1;
        }
        proof {
            if keys.contains(v as int) {
                let i = choose|i: int| 0 <= i < ints(hk).len() && ints(hk)[i] == v as int;
                assert(hk[i] == v);
                assert(gs[i] as int == hmask(v, kb.gmul, kb.gmask) as int);
                assert(in_grp(kb.hx.perm@, kb.hx.start@, kb.hx.fill@, i, gs[i] as int));
                let t = choose|t: int| kb.hx.start@[g as int] <= t < kb.hx.fill@[g as int] && #[trigger] kb.hx.perm@[t] as int == i;
                assert(hk[kb.hx.perm@[t] as int] != v);
            }
        }
        false
    }
}

/// The position of `v` in the key list of a hashed set (`None`: `v` is not a key): the coarse filter, then the
/// key's group.
pub fn kb_find(kb: &KeyBits, v: i64, Ghost(keys): Ghost<Seq<int>>) -> (r: Option<usize>)
    requires kb_ok(*kb, keys), !kb.dense,
    ensures
        r matches Some(i) ==> i < keys.len() && keys[i as int] == v as int,
        r is None ==> !keys.contains(v as int),
{
    if !kb_coarse(kb, v) {
        proof { if keys.contains(v as int) { assert(coarse_hit(*kb, v as int)); } }
        return None;
    }
    if kb.sorted {
        let ghost hk = kb.hkeys@;
        let r = pair_find(&kb.hkeys, &kb.hkeys, kb.hkeys.len(), &kb.ord, v, v);
        proof {
            assert(keys == ints(hk));
            if r is None && keys.contains(v as int) {
                let i = choose|i: int| 0 <= i < keys.len() && keys[i] == v as int;
                assert(hk[i] == v);
            }
        }
        return r;
    }
    let ghost hk = kb.hkeys@;
    let ghost gs = kb.hg@;
    let ghost nk = hk.len() as int;
    let g = hmask_exec(v, kb.gmul, kb.gmask) as usize;
    proof { assert(grp_ok(kb.hx.perm@, kb.hx.start@, kb.hx.fill@, gs, nk, g as int)); }
    let mut j = kb.hx.start[g] as usize;
    let e = kb.hx.fill[g] as usize;
    while j < e
        invariant
            kb_ok(*kb, keys), !kb.dense, hk == kb.hkeys@, gs == kb.hg@, nk == hk.len(), g as int == hmask(v, kb.gmul, kb.gmask) as int,
            g < kb.hx.ng, grp_ok(kb.hx.perm@, kb.hx.start@, kb.hx.fill@, gs, nk, g as int),
            kb.hx.start@[g as int] <= j, e == kb.hx.fill@[g as int],
            forall|t: int| kb.hx.start@[g as int] <= t < j ==> hk[#[trigger] kb.hx.perm@[t] as int] != v,
        decreases e - j,
    {
        let i = kb.hx.perm[j] as usize;
        if kb.hkeys[i] == v {
            proof {
                assert(keys == ints(hk));
                assert(0 <= i < ints(hk).len());
                assert(keys[i as int] == v as int);
            }
            return Some(i);
        }
        j = j + 1;
    }
    proof {
        if keys.contains(v as int) {
            let i = choose|i: int| 0 <= i < ints(hk).len() && ints(hk)[i] == v as int;
            assert(hk[i] == v);
            assert(gs[i] as int == hmask(v, kb.gmul, kb.gmask) as int);
            assert(in_grp(kb.hx.perm@, kb.hx.start@, kb.hx.fill@, i, gs[i] as int));
            let t = choose|t: int| kb.hx.start@[g as int] <= t < kb.hx.fill@[g as int] && #[trigger] kb.hx.perm@[t] as int == i;
            assert(hk[kb.hx.perm@[t] as int] != v);
        }
    }
    None
}

/// Key `i` of the set's index space: offset `i` of a dense set, position `i` of a hashed one.
pub open spec fn key_at(kb: KeyBits, i: int) -> int {
    if kb.dense { kb.base as int + i } else { kb.hkeys@[i] as int }
}

/// The words of a bitmap over the set's index space (an index `i` of `kb_index` lies in it).
pub fn kb_index_words(kb: &KeyBits) -> (w: usize)
    requires kb_wf(*kb),
    ensures kb.dense ==> w == kb.nw, !kb.dense ==> w as int == kb.hkeys@.len() / 64 + 1,
{
    if kb.dense { kb.nw } else { kb.hkeys.len() / 64 + 1 }
}

/// The index of `v` in the set: its offset in a dense set, its position in a hashed one (`None`: `v` is not a key).
pub fn kb_index(kb: &KeyBits, v: i64, Ghost(keys): Ghost<Seq<int>>) -> (r: Option<u64>)
    requires kb_ok(*kb, keys),
    ensures
        r matches Some(i) ==> key_at(*kb, i as int) == v as int
            && (if kb.dense { (i as int) / 64 < kb.nw } else { (i as int) < kb.hkeys@.len() }),
        r is None ==> !keys.contains(v as int),
{
    if kb.dense {
        let d = key_off(v, kb.base);
        if v >= kb.base && d < kb.span {
            if wbit_test(&kb.bits, kb.nw, d) {
                return Some(d);
            }
        }
        proof {
            if keys.contains(v as int) {
                assert(in_span(*kb, v as int) && wbit(kb.bits@, v as int - kb.base as int));
            }
        }
        None
    } else {
        match kb_find(kb, v, Ghost(keys)) {
            Some(i) => {
                proof { assert(ints(kb.hkeys@)[i as int] == kb.hkeys@[i as int] as int); }
                Some(i as u64)
            },
            None => None,
        }
    }
}

/// Whether `v` is one of the keys (`no_unwind`): the coarse filter, then the exact test.
#[inline(always)]
pub fn kb_has(kb: &KeyBits, v: i64, Ghost(keys): Ghost<Seq<int>>) -> (r: bool)
    requires kb_ok(*kb, keys),
    ensures r == keys.contains(v as int),
    no_unwind
{
    if !kb_coarse(kb, v) {
        return false;
    }
    kb_exact(kb, v, Ghost(keys))
}

/// One key more in a list's set.
pub proof fn lemma_ints_push(s: Seq<i64>, x: i64, v: int)
    ensures ints(s.push(x)).contains(v) == (ints(s).contains(v) || v == x as int),
{
    let a = ints(s);
    let b = ints(s.push(x));
    assert(b =~= a.push(x as int));
    if a.contains(v) {
        let t = choose|t: int| 0 <= t < a.len() && a[t] == v;
        assert(b[t] == v);
    }
    if b.contains(v) && v != x as int {
        let t = choose|t: int| 0 <= t < b.len() && b[t] == v;
        assert(t < a.len() && a[t] == v);
    }
    if v == x as int {
        assert(b[a.len() as int] == v);
    }
}

/// Every key passes the coarse filter.
pub proof fn lemma_key_coarse(kb: KeyBits, keys: Seq<int>, v: int)
    requires kb_ok(kb, keys), keys.contains(v),
    ensures coarse_hit(kb, v),
{
}

} // verus!
