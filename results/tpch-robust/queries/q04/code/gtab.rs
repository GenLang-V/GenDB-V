//! Growable group tables of Q4 with a hash index on the priority bytes (`GTab`).
//!
//! The groups are the dense vectors `reps` / `counts` (`tbl_ok` with `ng == reps.len()`, any number of groups). The
//! index `idx` is a linear-probing table without wrap-around: slot `s` holds `g + 1` for group `g`, or 0 (free); the
//! home slot of a key is `home(key, mask)`. Every group has a slot at or after its home slot with no free slot in
//! between (`slot_ok`), so a probe from the home slot that meets a free slot (or the end) proves the key absent. The
//! index is a speed-up only: when an insertion reaches the end of `idx`, the table drops its index (`mask == 0`) and
//! finds keys by a scan of its groups from then on. The table keeps the hash of each group (`gh`) and of the group in
//! each used slot (`ih`, `hashes_ok`): a probe compares bytes only where the hashes agree, growth and merges hash no
//! text. A 256-entry hint cache (by the low byte of the hash) is tried first when a row is counted.
use vstd::prelude::*;
use crate::agent::cols::*;
use crate::agent::lists::*;
use crate::agent::table::*;

verus! {

/// Entries of the hint cache.
pub const GCACHE: usize = 256;

pub struct GTab {
    pub reps: Vec<usize>,
    pub counts: Vec<u64>,
    pub idx: Vec<usize>,
    pub mask: usize,
    pub cache: Vec<usize>,
    pub gh: Vec<u64>,
    pub ih: Vec<u64>,
}

/// One multiply step of the text hash.
pub open spec fn wmix(h: u64, w: u64) -> u64 {
    ((((h ^ w) as u64) as int * 0x9E37_79B9_7F4A_7C15) % 0x1_0000_0000_0000_0000) as u64
}

/// The little-endian word of bytes `[i, i + 8)` of `s`.
pub open spec fn wword(s: Seq<u8>, i: int) -> u64 {
    (s[i] as u64) | ((s[i + 1] as u64) << 8u64) | ((s[i + 2] as u64) << 16u64) | ((s[i + 3] as u64) << 24u64)
        | ((s[i + 4] as u64) << 32u64) | ((s[i + 5] as u64) << 40u64) | ((s[i + 6] as u64) << 48u64)
        | ((s[i + 7] as u64) << 56u64)
}

/// The word of an 8-byte slice (the compiler merges the loads).
#[inline(always)]
pub fn load8(ws: &[u8]) -> (w: u64)
    requires ws@.len() == 8,
    ensures w == wword(ws@, 0),
{
    (ws[0] as u64) | ((ws[1] as u64) << 8u64) | ((ws[2] as u64) << 16u64) | ((ws[3] as u64) << 24u64)
        | ((ws[4] as u64) << 32u64) | ((ws[5] as u64) << 40u64) | ((ws[6] as u64) << 48u64)
        | ((ws[7] as u64) << 56u64)
}

/// Equal words have equal bytes.
pub proof fn lemma_wword_inj(x: Seq<u8>, y: Seq<u8>)
    requires x.len() == 8, y.len() == 8, wword(x, 0) == wword(y, 0),
    ensures x == y,
{
    let (a0, a1, a2, a3, a4, a5, a6, a7) = (x[0] as u64, x[1] as u64, x[2] as u64, x[3] as u64, x[4] as u64, x[5] as u64, x[6] as u64, x[7] as u64);
    let (b0, b1, b2, b3, b4, b5, b6, b7) = (y[0] as u64, y[1] as u64, y[2] as u64, y[3] as u64, y[4] as u64, y[5] as u64, y[6] as u64, y[7] as u64);
    assert(a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4 && a5 == b5 && a6 == b6 && a7 == b7) by (bit_vector)
        requires
            a0 < 256, a1 < 256, a2 < 256, a3 < 256, a4 < 256, a5 < 256, a6 < 256, a7 < 256,
            b0 < 256, b1 < 256, b2 < 256, b3 < 256, b4 < 256, b5 < 256, b6 < 256, b7 < 256,
            (a0 | (a1 << 8u64) | (a2 << 16u64) | (a3 << 24u64) | (a4 << 32u64) | (a5 << 40u64) | (a6 << 48u64) | (a7 << 56u64))
                == (b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64));
    assert forall|t: int| 0 <= t < 8 implies x[t] == y[t] by {
        if t == 0 { assert(a0 == b0); } else if t == 1 { assert(a1 == b1); } else if t == 2 { assert(a2 == b2); }
        else if t == 3 { assert(a3 == b3); } else if t == 4 { assert(a4 == b4); } else if t == 5 { assert(a5 == b5); }
        else if t == 6 { assert(a6 == b6); } else { assert(a7 == b7); }
    }
    assert(x =~= y);
}

/// The hash state after the first `m` words of `s`.
pub open spec fn whash(s: Seq<u8>, m: nat) -> u64
    decreases m,
{
    if m == 0 { 0x243F_6A88_85A3_08D3 } else { wmix(whash(s, (m - 1) as nat), wword(s, 8 * (m - 1))) }
}

/// The bytes `[a, a + r)` of `s` as a little-endian word (`r <= 8`).
pub open spec fn wtail(s: Seq<u8>, a: int, r: nat) -> u64
    decreases r,
{
    if r == 0 { 0 } else { (wtail(s, a, (r - 1) as nat) | ((s[a + r - 1] as u64) << ((8 * (r - 1)) as u64))) as u64 }
}

/// The text hash: the words, then the tail bytes with the length, then a fold of the high half.
pub open spec fn tkh(s: Seq<u8>) -> u64 {
    let nw: nat = s.len() / 8;
    let m = wmix(whash(s, nw), (wtail(s, (8 * nw) as int, (s.len() - 8 * nw) as nat) ^ (s.len() as u64)) as u64);
    m ^ (m >> 32u64)
}

/// The home slot of a key.
pub open spec fn home(kb: Seq<u8>, mask: usize) -> int {
    ((tkh(kb) as usize) & mask) as int
}

/// Slot `s` holds group `g`, at or after the home slot of its key, with no free slot in between.
pub open spec fn slot_ok(o: OCols, reps: Seq<usize>, idx: Seq<usize>, mask: usize, g: int, s: int) -> bool {
    let h = home(tkey(o, reps, g), mask);
    &&& 0 <= s < idx.len()
    &&& idx[s] == g + 1
    &&& h <= s
    &&& forall|x: int| h <= x < s ==> #[trigger] idx[x] != 0
}

/// Group `g` has a slot.
pub open spec fn has_slot(o: OCols, reps: Seq<usize>, idx: Seq<usize>, mask: usize, g: int) -> bool {
    exists|s: int| #[trigger] slot_ok(o, reps, idx, mask, g, s)
}

/// The index covers the first `n` groups (or is dropped: `mask == 0`).
pub open spec fn idx_ok(o: OCols, reps: Seq<usize>, idx: Seq<usize>, mask: usize, n: int) -> bool {
    mask == 0 || {
        &&& mask < idx.len()
        &&& forall|s: int| 0 <= s < idx.len() ==> #[trigger] idx[s] <= n
        &&& forall|g: int| 0 <= g < n ==> #[trigger] has_slot(o, reps, idx, mask, g)
    }
}

/// A group table of the row list `p`.
pub open spec fn gt_ok(o: OCols, t: GTab, p: Seq<usize>) -> bool {
    &&& t.reps@.len() == t.counts@.len()
    &&& tbl_ok(o, t.reps@, t.counts@, t.reps@.len() as int, p)
    &&& t.cache@.len() == GCACHE
    &&& idx_ok(o, t.reps@, t.idx@, t.mask, t.reps@.len() as int)
    &&& hashes_ok(o, t.reps@, t.gh@, t.idx@, t.ih@)
    &&& t.mask == 0 ==> t.idx@.len() == 0
}

/// The hash of each group's key, and of the key of the group in each used slot.
pub open spec fn hashes_ok(o: OCols, reps: Seq<usize>, gh: Seq<u64>, idx: Seq<usize>, ih: Seq<u64>) -> bool {
    &&& gh.len() == reps.len()
    &&& forall|g: int| 0 <= g < reps.len() ==> #[trigger] gh[g] == tkh(tkey(o, reps, g))
    &&& ih.len() == idx.len()
    &&& forall|s: int| 0 <= s < idx.len() && idx[s] != 0 && idx[s] <= reps.len() ==> #[trigger] ih[s] == tkh(tkey(o, reps, idx[s] - 1))
}

/// `tkh(bytes [a, b))`: 8 bytes per step (little-endian words), then the tail.
#[inline(always)]
pub fn text_hash(o: &OCols, a: usize, b: usize) -> (h: u64)
    requires a <= b <= o.pbytes@.len(),
    ensures h == tkh(o.pbytes@.subrange(a as int, b as int)),
{
    let ghost kb = o.pbytes@.subrange(a as int, b as int);
    let n = b - a;
    let nw = n / 8;
    let mut h: u64 = 0x243F_6A88_85A3_08D3;
    let mut i: usize = 0;
    while i < nw
        invariant
            a <= b <= o.pbytes@.len(),
            n == b - a,
            nw == n / 8,
            i <= nw,
            kb == o.pbytes@.subrange(a as int, b as int),
            h == whash(kb, i as nat),
        decreases nw - i,
    {
        let x = a + 8 * i;
        let ws = &o.pbytes[x..x + 8];
        let w = load8(ws);
        proof {
            assert(ws@ =~= kb.subrange(8 * i, 8 * i + 8));
            assert(wword(ws@, 0) == wword(kb, 8 * i));
        }
        let ghost h0 = h;
        let y = ((h ^ w) as u64) as u128;
        assert(y * 0x9E37_79B9_7F4A_7C15 <= 0xFFFF_FFFF_FFFF_FFFFu128 * 0x9E37_79B9_7F4A_7C15) by (nonlinear_arith)
            requires y <= 0xFFFF_FFFF_FFFF_FFFFu128;
        h = ((y * 0x9E37_79B9_7F4A_7C15u128) % 0x1_0000_0000_0000_0000u128) as u64;
        proof {
            assert(h == wmix(h0, wword(kb, 8 * i)));
            assert(((i + 1) as nat - 1) as nat == i as nat);
        }
        i = i + 1;
    }
    let base = a + 8 * nw;
    let r = n - 8 * nw;
    assert(r < 8);
    let mut t: u64 = 0;
    let mut j: usize = 0;
    while j < r
        invariant
            a <= b <= o.pbytes@.len(),
            n == b - a,
            nw == n / 8,
            base == a + 8 * nw,
            r == n - 8 * nw,
            r < 8,
            j <= r,
            kb == o.pbytes@.subrange(a as int, b as int),
            t == wtail(kb, 8 * nw, j as nat),
        decreases r - j,
    {
        proof {
            assert(kb[8 * nw + j] == o.pbytes@[base + j]);
        }
        let bt = o.pbytes[base + j];
        let sh: u64 = (8 * j) as u64;
        t = t | ((bt as u64) << sh);
        proof {
            assert(((j + 1) as nat - 1) as nat == j as nat);
        }
        j = j + 1;
    }
    let y = ((h ^ (t ^ (n as u64))) as u64) as u128;
    assert(y * 0x9E37_79B9_7F4A_7C15 <= 0xFFFF_FFFF_FFFF_FFFFu128 * 0x9E37_79B9_7F4A_7C15) by (nonlinear_arith)
        requires y <= 0xFFFF_FFFF_FFFF_FFFFu128;
    let m = ((y * 0x9E37_79B9_7F4A_7C15u128) % 0x1_0000_0000_0000_0000u128) as u64;
    proof {
        assert(kb.len() == n);
    }
    m ^ (m >> 32)
}

/// An empty table.
pub fn gt_new(Ghost(o): Ghost<OCols>) -> (t: GTab)
    ensures gt_ok(o, t, Seq::empty()),
{
    let t = GTab { reps: Vec::new(), counts: Vec::new(), idx: vec![0usize; 32], mask: 15, cache: vec![0usize; GCACHE],
        gh: Vec::new(), ih: vec![0u64; 32] };
    proof {
        lemma_tbl_empty(o, t.reps@, t.counts@);
    }
    t
}

/// The group of the priority bytes `[a, b)` (hash `h`), or `reps.len()` when no group has them.
#[inline(always)]
pub fn gt_find(o: &OCols, t: &GTab, a: usize, b: usize, h: u64, Ghost(p): Ghost<Seq<usize>>) -> (g: usize)
    requires
        ocols_wf(*o),
        a <= b <= o.pbytes@.len(),
        h == tkh(o.pbytes@.subrange(a as int, b as int)),
        gt_ok(*o, *t, p),
    ensures
        g <= t.reps@.len(),
        g < t.reps@.len() ==> tkey(*o, t.reps@, g as int) == o.pbytes@.subrange(a as int, b as int),
        g == t.reps@.len() ==> !in_tbl(*o, t.reps@, t.reps@.len() as int, o.pbytes@.subrange(a as int, b as int)),
{
    let ghost kb = o.pbytes@.subrange(a as int, b as int);
    let ng = t.reps.len();
    proof {
        lemma_tbl_facts(*o, t.reps@, t.counts@, ng as int, p);
    }
    if t.mask == 0 {
        return find_slot(o, &t.reps, ng, a, b);
    }
    let hu = h as usize;
    let mk = t.mask;
    let s0 = hu & mk;
    let mut s = s0;
    let n = t.idx.len();
    proof {
        assert(s0 == home(kb, t.mask));
        assert(s0 <= mk) by (bit_vector) requires s0 == hu & mk;
    }
    while s < n
        invariant
            ocols_wf(*o),
            a <= b <= o.pbytes@.len(),
            ng == t.reps@.len(),
            n == t.idx@.len(),
            n == t.ih@.len(),
            gt_ok(*o, *t, p),
            reps_ok(*o, t.reps@, ng as int),
            t.mask != 0,
            s0 == home(kb, t.mask),
            kb == o.pbytes@.subrange(a as int, b as int),
            h == tkh(kb),
            s0 <= s <= n,
            forall|x: int| s0 <= x < s ==> #[trigger] t.idx@[x] != 0 && tkey(*o, t.reps@, t.idx@[x] - 1) != kb,
        decreases n - s,
    {
        let e = t.idx[s];
        if e == 0 {
            proof {
                lemma_gt_absent(*o, *t, p, kb, s as int);
            }
            return ng;
        }
        assert(t.idx@[s as int] <= ng);
        if t.ih[s] == h {
            let r = t.reps[e - 1];
            assert(r < o.no);
            let eq = same_key(o, a, b, r);
            assert(eq == (kb == prio(*o, r as int)));
            if eq {
                return e - 1;
            }
            assert(prio(*o, t.reps@[e - 1] as int) != kb);
        } else {
            assert(t.ih@[s as int] == tkh(tkey(*o, t.reps@, t.idx@[s as int] - 1)));
        }
        assert(e == t.idx@[s as int]);
        assert(tkey(*o, t.reps@, t.idx@[s as int] - 1) != kb);
        let ghost s1 = s;
        s = s + 1;
        assert forall|x: int| s0 <= x < s implies #[trigger] t.idx@[x] != 0 && tkey(*o, t.reps@, t.idx@[x] - 1) != kb by {
            if x < s1 {
            } else {
                assert(x == s1);
            }
        }
    }
    proof {
        lemma_gt_absent(*o, *t, p, kb, s as int);
    }
    ng
}

/// A probe from the home slot of `kb` that saw only other keys in `[home, s)` and stops at a free slot `s` (or the
/// end) proves `kb` absent.
proof fn lemma_gt_absent(o: OCols, t: GTab, p: Seq<usize>, kb: Seq<u8>, s: int)
    requires
        gt_ok(o, t, p),
        t.mask != 0,
        home(kb, t.mask) <= s <= t.idx@.len(),
        s == t.idx@.len() || t.idx@[s] == 0,
        forall|x: int| home(kb, t.mask) <= x < s ==> #[trigger] t.idx@[x] != 0 && tkey(o, t.reps@, t.idx@[x] - 1) != kb,
    ensures !in_tbl(o, t.reps@, t.reps@.len() as int, kb),
{
    if in_tbl(o, t.reps@, t.reps@.len() as int, kb) {
        let g = choose|g: int| 0 <= g < t.reps@.len() && tkey(o, t.reps@, g) == kb;
        assert(has_slot(o, t.reps@, t.idx@, t.mask, g));
        let sg = choose|sg: int| #[trigger] slot_ok(o, t.reps@, t.idx@, t.mask, g, sg);
        if sg < s {
            assert(t.idx@[sg] != 0 && tkey(o, t.reps@, t.idx@[sg] - 1) != kb);
        } else if sg == s {
        } else {
            assert(t.idx@[s] != 0);
        }
    }
}

/// The slot hashes stay right after slot `s` gets group `g` with hash `h`.
proof fn lemma_ih_put(o: OCols, reps: Seq<usize>, i0: Seq<usize>, h0: Seq<u64>, i1: Seq<usize>, h1: Seq<u64>, s: int, g: int, h: u64)
    requires
        0 <= s < i0.len(),
        i0.len() == h0.len(),
        i1 == i0.update(s, (g + 1) as usize),
        h1 == h0.update(s, h),
        0 <= g < reps.len(),
        g + 1 <= usize::MAX,
        h == tkh(tkey(o, reps, g)),
        forall|x: int| 0 <= x < i0.len() && i0[x] != 0 && i0[x] <= reps.len() ==> #[trigger] h0[x] == tkh(tkey(o, reps, i0[x] - 1)),
    ensures
        forall|x: int| 0 <= x < i1.len() && i1[x] != 0 && i1[x] <= reps.len() ==> #[trigger] h1[x] == tkh(tkey(o, reps, i1[x] - 1)),
{
    assert forall|x: int| 0 <= x < i1.len() && i1[x] != 0 && i1[x] <= reps.len() implies #[trigger] h1[x] == tkh(tkey(o, reps, i1[x] - 1)) by {
        if x != s {
            assert(i1[x] == i0[x] && h1[x] == h0[x]);
        } else {
            assert(i1[x] == (g + 1) as usize);
            assert(i1[x] - 1 == g);
        }
    }
}

/// The index of the groups below `g` with group `g` put into the free slot `s` after its home slot: the index of the
/// groups below `g + 1`.
proof fn lemma_idx_put(o: OCols, reps: Seq<usize>, i0: Seq<usize>, i1: Seq<usize>, mask: usize, s: int, g: int)
    requires
        mask != 0,
        idx_ok(o, reps, i0, mask, g),
        0 <= s < i0.len(),
        i0[s] == 0,
        0 <= g,
        g + 1 <= usize::MAX,
        i1 == i0.update(s, (g + 1) as usize),
        home(tkey(o, reps, g), mask) <= s,
        forall|x: int| home(tkey(o, reps, g), mask) <= x < s ==> #[trigger] i0[x] != 0,
    ensures
        idx_ok(o, reps, i1, mask, g + 1),
{
    assert forall|x: int| 0 <= x < i1.len() implies #[trigger] i1[x] <= g + 1 by {
        if x != s {
            assert(i1[x] == i0[x]);
        }
    }
    assert forall|q: int| 0 <= q < g + 1 implies #[trigger] has_slot(o, reps, i1, mask, q) by {
        if q < g {
            assert(has_slot(o, reps, i0, mask, q));
            let y = choose|y: int| #[trigger] slot_ok(o, reps, i0, mask, q, y);
            assert(i0[y] == q + 1);
            assert(y != s);
            assert forall|x: int| home(tkey(o, reps, q), mask) <= x < y implies #[trigger] i1[x] != 0 by {
                assert(i0[x] != 0);
            }
            assert(slot_ok(o, reps, i1, mask, q, y));
        } else {
            assert forall|x: int| home(tkey(o, reps, q), mask) <= x < s implies #[trigger] i1[x] != 0 by {
                assert(i0[x] != 0);
            }
            assert(slot_ok(o, reps, i1, mask, q, s));
        }
    }
}

/// Puts group `g` (key hash `h`) into an index of the groups below `g`; drops the index when the probe reaches its
/// end.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
fn gt_index_put(Ghost(o): Ghost<OCols>, t: &mut GTab, g: usize, h: u64)
    requires
        g < old(t).reps@.len(),
        h == tkh(tkey(o, old(t).reps@, g as int)),
        idx_ok(o, old(t).reps@, old(t).idx@, old(t).mask, g as int),
        old(t).mask == 0 ==> old(t).idx@.len() == 0,
        old(t).ih@.len() == old(t).idx@.len(),
        forall|s: int| 0 <= s < old(t).idx@.len() && old(t).idx@[s] != 0 && old(t).idx@[s] <= old(t).reps@.len()
            ==> #[trigger] old(t).ih@[s] == tkh(tkey(o, old(t).reps@, old(t).idx@[s] - 1)),
    ensures
        final(t).reps@ == old(t).reps@,
        final(t).counts@ == old(t).counts@,
        final(t).cache@ == old(t).cache@,
        final(t).gh@ == old(t).gh@,
        idx_ok(o, final(t).reps@, final(t).idx@, final(t).mask, g + 1),
        final(t).mask == 0 ==> final(t).idx@.len() == 0,
        old(t).mask == 0 ==> final(t).idx@ == old(t).idx@ && final(t).mask == 0,
        final(t).ih@.len() == final(t).idx@.len(),
        forall|s: int| 0 <= s < final(t).idx@.len() && final(t).idx@[s] != 0 && final(t).idx@[s] <= final(t).reps@.len()
            ==> #[trigger] final(t).ih@[s] == tkh(tkey(o, final(t).reps@, final(t).idx@[s] - 1)),
{
    if t.mask == 0 {
        return;
    }
    let nr = t.reps.len();
    let ghost kb = tkey(o, t.reps@, g as int);
    let hu = h as usize;
    let mk = t.mask;
    let s0 = hu & mk;
    let mut s = s0;
    let n = t.idx.len();
    proof {
        assert(s0 <= mk) by (bit_vector) requires s0 == hu & mk;
        assert(s0 == home(kb, t.mask));
    }
    while s < n
        invariant
            n == t.idx@.len(),
            n == t.ih@.len(),
            t.reps@ == old(t).reps@,
            t.counts@ == old(t).counts@,
            t.cache@ == old(t).cache@,
            t.gh@ == old(t).gh@,
            t.idx@ == old(t).idx@,
            t.ih@ == old(t).ih@,
            t.mask == old(t).mask,
            t.mask != 0,
            s0 == home(kb, t.mask),
            kb == tkey(o, t.reps@, g as int),
            h == tkh(kb),
            g < nr,
            nr == t.reps@.len(),
            forall|x: int| 0 <= x < t.idx@.len() && t.idx@[x] != 0 && t.idx@[x] <= t.reps@.len()
                ==> #[trigger] t.ih@[x] == tkh(tkey(o, t.reps@, t.idx@[x] - 1)),
            idx_ok(o, old(t).reps@, old(t).idx@, old(t).mask, g as int),
            s0 <= s,
            forall|x: int| s0 <= x < s ==> #[trigger] t.idx@[x] != 0,
        decreases n - s,
    {
        if t.idx[s] == 0 {
            let ghost (i0, h0) = (t.idx@, t.ih@);
            t.idx[s] = g + 1;
            t.ih[s] = h;
            proof {
                lemma_idx_put(o, t.reps@, i0, t.idx@, t.mask, s as int, g as int);
                lemma_ih_put(o, t.reps@, i0, h0, t.idx@, t.ih@, s as int, g as int, h);
            }
            return;
        }
        s = s + 1;
    }
    t.idx = Vec::new();
    t.ih = Vec::new();
    t.mask = 0;
}

/// Doubles the index (rebuilt from the groups and their stored hashes) when it is half full.
fn gt_grow(Ghost(o): Ghost<OCols>, t: &mut GTab)
    requires
        reps_ok(o, old(t).reps@, old(t).reps@.len() as int),
        idx_ok(o, old(t).reps@, old(t).idx@, old(t).mask, old(t).reps@.len() as int),
        hashes_ok(o, old(t).reps@, old(t).gh@, old(t).idx@, old(t).ih@),
        old(t).mask == 0 ==> old(t).idx@.len() == 0,
    ensures
        final(t).reps@ == old(t).reps@,
        final(t).counts@ == old(t).counts@,
        final(t).cache@ == old(t).cache@,
        final(t).gh@ == old(t).gh@,
        idx_ok(o, final(t).reps@, final(t).idx@, final(t).mask, final(t).reps@.len() as int),
        hashes_ok(o, final(t).reps@, final(t).gh@, final(t).idx@, final(t).ih@),
        final(t).mask == 0 ==> final(t).idx@.len() == 0,
{
    let ng = t.reps.len();
    if t.mask == 0 || ng < t.mask / 2 {
        return;
    }
    if t.mask >= 0x1000_0000 {
        t.idx = Vec::new();
        t.ih = Vec::new();
        t.mask = 0;
        return;
    }
    let cap = (t.mask + 1) * 2;
    t.idx = vec![0usize; 2 * cap];
    t.ih = vec![0u64; 2 * cap];
    t.mask = cap - 1;
    let mut g: usize = 0;
    while g < ng
        invariant
            ng == t.reps@.len(),
            reps_ok(o, t.reps@, ng as int),
            t.reps@ == old(t).reps@,
            t.counts@ == old(t).counts@,
            t.cache@ == old(t).cache@,
            t.gh@ == old(t).gh@,
            t.gh@.len() == ng,
            forall|x: int| 0 <= x < ng ==> #[trigger] t.gh@[x] == tkh(tkey(o, t.reps@, x)),
            g <= ng,
            idx_ok(o, t.reps@, t.idx@, t.mask, g as int),
            t.mask == 0 ==> t.idx@.len() == 0,
            t.ih@.len() == t.idx@.len(),
            forall|s: int| 0 <= s < t.idx@.len() && t.idx@[s] != 0 && t.idx@[s] <= t.reps@.len()
                ==> #[trigger] t.ih@[s] == tkh(tkey(o, t.reps@, t.idx@[s] - 1)),
        decreases ng - g,
    {
        let h = t.gh[g];
        gt_index_put(Ghost(o), t, g, h);
        g = g + 1;
    }
}

/// Counts `c` more rows of key `kb` (the priority of row `r`, bytes `[a, b)`, hash `h`) into its group: the table of
/// `pa` becomes the table of `pb`, a list whose counts differ from `pa`'s only at `kb` (by `c`).
pub fn gt_put(o: &OCols, t: &mut GTab, r: usize, a: usize, b: usize, c: u64, h: u64, Ghost(pa): Ghost<Seq<usize>>,
    Ghost(pb): Ghost<Seq<usize>>)
    requires
        ocols_wf(*o),
        r < o.no,
        a <= b <= o.pbytes@.len(),
        o.pbytes@.subrange(a as int, b as int) == prio(*o, r as int),
        h == tkh(prio(*o, r as int)),
        gt_ok(*o, *old(t), pa),
        forall|x: Seq<u8>| #[trigger] cnt_list(*o, pb, x) == cnt_list(*o, pa, x) + if x == prio(*o, r as int) { c as int } else { 0 },
        forall|x: usize| pa.contains(x) ==> pb.contains(x),
        forall|m: int| 0 <= m < pb.len() ==> pa.contains(#[trigger] pb[m]) || prio(*o, pb[m] as int) == prio(*o, r as int),
        pb.contains(r),
        cnt_list(*o, pa, prio(*o, r as int)) + c <= u64::MAX,
    ensures
        gt_ok(*o, *final(t), pb),
{
    let ghost kb = prio(*o, r as int);
    let g = gt_find(o, t, a, b, h, Ghost(pa));
    let ng = t.reps.len();
    let hs = (h & 255) as usize;
    assert(hs < GCACHE) by (bit_vector) requires hs == (h & 255) as usize;
    proof {
        lemma_tbl_facts(*o, t.reps@, t.counts@, ng as int, pa);
    }
    if g < ng {
        let x = t.counts[g];
        let ghost c0 = t.counts@;
        t.counts.set(g, x + c);
        t.cache.set(hs, g);
        proof {
            lemma_tbl_step_found(*o, t.reps@, c0, t.counts@, ng as int, g as int, pa, pb, kb, c as nat);
        }
    } else {
        let ghost (r0, c0, i0, g0) = (t.reps@, t.counts@, t.idx@, t.gh@);
        t.reps.push(r);
        t.counts.push(c);
        t.gh.push(h);
        t.cache.set(hs, ng);
        proof {
            lemma_tbl_step_new(*o, r0, c0, t.reps@, t.counts@, ng as int, pa, pb, kb);
            // The index of the old groups is unchanged by the push.
            if t.mask != 0 {
                assert forall|q: int| 0 <= q < ng implies #[trigger] has_slot(*o, t.reps@, t.idx@, t.mask, q) by {
                    assert(has_slot(*o, r0, i0, t.mask, q));
                    let y = choose|y: int| #[trigger] slot_ok(*o, r0, i0, t.mask, q, y);
                    assert(tkey(*o, t.reps@, q) == tkey(*o, r0, q));
                    assert(slot_ok(*o, t.reps@, t.idx@, t.mask, q, y));
                }
            }
            assert forall|q: int| 0 <= q < t.reps@.len() implies #[trigger] t.gh@[q] == tkh(tkey(*o, t.reps@, q)) by {
                if q < ng {
                    assert(t.gh@[q] == g0[q]);
                    assert(tkey(*o, t.reps@, q) == tkey(*o, r0, q));
                }
            }
            assert forall|s: int| 0 <= s < t.idx@.len() && t.idx@[s] != 0 && t.idx@[s] <= t.reps@.len() implies
                #[trigger] t.ih@[s] == tkh(tkey(*o, t.reps@, t.idx@[s] - 1)) by {
                assert(t.idx@[s] <= r0.len());
                assert(tkey(*o, t.reps@, t.idx@[s] - 1) == tkey(*o, r0, t.idx@[s] - 1));
            }
            lemma_tbl_facts(*o, t.reps@, t.counts@, ng + 1, pb);
        }
        gt_index_put(Ghost(*o), t, ng, h);
        gt_grow(Ghost(*o), t);
    }
}

/// Counts row `r` (priority bytes `[a, b)`) into the table of `p`: its hash, then the group in the hint cache entry of
/// the hash when the stored hashes agree, else the index.
#[inline(always)]
pub fn gt_add_row(o: &OCols, t: &mut GTab, r: usize, a: usize, b: usize, Ghost(p): Ghost<Seq<usize>>)
    requires
        ocols_wf(*o),
        r < o.no,
        a <= b <= o.pbytes@.len(),
        o.pbytes@.subrange(a as int, b as int) == prio(*o, r as int),
        gt_ok(*o, *old(t), p),
        p.len() < u64::MAX,
    ensures
        gt_ok(*o, *final(t), p.push(r)),
{
    proof {
        lemma_push_facts(*o, p, r);
        lemma_cnt_le(*o, p, prio(*o, r as int));
    }
    let ng = t.reps.len();
    proof {
        lemma_tbl_facts(*o, t.reps@, t.counts@, ng as int, p);
    }
    let h = text_hash(o, a, b);
    let hs = (h & 255) as usize;
    assert(hs < GCACHE) by (bit_vector) requires hs == (h & 255) as usize;
    let hint = t.cache[hs];
    if hint < ng && t.gh[hint] == h && same_key(o, a, b, t.reps[hint]) {
        let x = t.counts[hint];
        let ghost c0 = t.counts@;
        t.counts.set(hint, x + 1);
        proof {
            lemma_tbl_step_found(*o, t.reps@, c0, t.counts@, ng as int, hint as int, p, p.push(r), prio(*o, r as int), 1nat);
        }
        return;
    }
    gt_put(o, t, r, a, b, 1, h, Ghost(p), Ghost(p.push(r)));
}

/// Adds the groups of `t2` (the table of `p2`) to `t` (the table of `p1`), with their stored hashes.
pub fn gt_merge(o: &OCols, t: &mut GTab, t2: &GTab, Ghost(p1): Ghost<Seq<usize>>, Ghost(p2): Ghost<Seq<usize>>)
    requires
        ocols_wf(*o),
        gt_ok(*o, *old(t), p1),
        gt_ok(*o, *t2, p2),
        p1.len() + p2.len() <= u64::MAX,
    ensures
        gt_ok(*o, *final(t), p1 + p2),
{
    let ng2 = t2.reps.len();
    proof {
        lemma_merged_start(*o, p1, p2, t2.reps@);
        lemma_tbl_facts(*o, t2.reps@, t2.counts@, ng2 as int, p2);
    }
    let mut s: usize = 0;
    while s < ng2
        invariant
            ocols_wf(*o),
            ng2 == t2.reps@.len(),
            gt_ok(*o, *t2, p2),
            reps_ok(*o, t2.reps@, ng2 as int),
            p1.len() + p2.len() <= u64::MAX,
            s <= ng2,
            gt_ok(*o, *t, merged(*o, p1, p2, t2.reps@, s as int)),
        decreases ng2 - s,
    {
        let ghost pa = merged(*o, p1, p2, t2.reps@, s as int);
        let ghost pb = merged(*o, p1, p2, t2.reps@, s + 1);
        let ghost kb = tkey(*o, t2.reps@, s as int);
        proof {
            lemma_merged_step(*o, p1, p2, t2.reps@, t2.counts@, ng2 as int, s as int);
            lemma_tbl_facts(*o, t2.reps@, t2.counts@, ng2 as int, p2);
            assert(t2.counts@[s as int] as int == cnt_list(*o, p2, kb));
            lemma_cnt_append(*o, p1, p2, kb);
            lemma_cnt_le(*o, p1 + p2, kb);
        }
        let r2 = t2.reps[s];
        let (a, b) = prio_extent(o, r2);
        let h = t2.gh[s];
        gt_put(o, t, r2, a, b, t2.counts[s], h, Ghost(pa), Ghost(pb));
        s = s + 1;
    }
    proof {
        lemma_merged_end(*o, p1, p2, t2.reps@, t2.counts@, ng2 as int);
    }
}

} // verus!
