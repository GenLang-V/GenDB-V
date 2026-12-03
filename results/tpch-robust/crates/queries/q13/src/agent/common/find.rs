//! First occurrence of a short byte literal inside a byte range `[from, to)` of a larger buffer, by windows of 64
//! start positions: a branch-free pass over one window (`window_first`) yields the first position whose first (up
//! to) four bytes match the literal, and the OR of the window's bytes; only at that position is the whole literal
//! compared. Every function is `no_unwind` (usable in worker tasks); slice lengths are passed in (`nbytes`).
//!
//! Positions are absolute indices into `bytes`; `occ(bytes, lit, q, to)` says the literal occurs at `q` and ends
//! at or before `to`.
use vstd::prelude::*;

verus! {

/// `lit` occurs at byte `q` of `bytes` and ends at or before `to`.
pub open spec fn occ(bytes: Seq<u8>, lit: Seq<u8>, q: int, to: int) -> bool {
    &&& 0 <= q
    &&& q + lit.len() <= to
    &&& to <= bytes.len()
    &&& forall|k: int| 0 <= k < lit.len() ==> #[trigger] bytes[q + k] == lit[k]
}

/// No occurrence of `lit` (ending at or before `to`) starts in `[a, b)`.
pub open spec fn no_occ(bytes: Seq<u8>, lit: Seq<u8>, a: int, b: int, to: int) -> bool {
    forall|q: int| a <= q < b ==> !#[trigger] occ(bytes, lit, q, to)
}

/// Byte `q` starts with the literal's first `min(|lit|, 4)` bytes.
pub open spec fn pre4(bytes: Seq<u8>, q: int, lit: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < lit.len() && k < 4 ==> #[trigger] bytes[q + k] == lit[k]
}

/// The comparison pattern of the literal's first four bytes: bytes `c0..c3` and masks `k1..k3` (all ones below the
/// literal's length, zero beyond it, so a masked comparison past the literal always holds).
#[derive(Clone, Copy)]
pub struct Prefix {
    pub c0: u8,
    pub c1: u8,
    pub c2: u8,
    pub c3: u8,
    pub k1: u8,
    pub k2: u8,
    pub k3: u8,
}

pub open spec fn prefix_ok(pf: Prefix, lit: Seq<u8>) -> bool {
    &&& lit.len() >= 1 && pf.c0 == lit[0]
    &&& pf.k1 == (if lit.len() > 1 { 0xffu8 } else { 0u8 }) && pf.c1 == (if lit.len() > 1 { lit[1] } else { 0u8 })
    &&& pf.k2 == (if lit.len() > 2 { 0xffu8 } else { 0u8 }) && pf.c2 == (if lit.len() > 2 { lit[2] } else { 0u8 })
    &&& pf.k3 == (if lit.len() > 3 { 0xffu8 } else { 0u8 }) && pf.c3 == (if lit.len() > 3 { lit[3] } else { 0u8 })
}

/// The comparison pattern of `lit` (`m` bytes, at least one).
pub fn prefix_of(lit: &Vec<u8>, m: usize) -> (pf: Prefix)
    requires m == lit@.len(), m >= 1,
    ensures prefix_ok(pf, lit@),
    no_unwind
{
    Prefix {
        c0: lit[0],
        c1: if m > 1 { lit[1] } else { 0u8 }, k1: if m > 1 { 0xffu8 } else { 0u8 },
        c2: if m > 2 { lit[2] } else { 0u8 }, k2: if m > 2 { 0xffu8 } else { 0u8 },
        c3: if m > 3 { lit[3] } else { 0u8 }, k3: if m > 3 { 0xffu8 } else { 0u8 },
    }
}

/// An occurrence starts with the literal's prefix.
pub proof fn lemma_occ_pre4(bytes: Seq<u8>, lit: Seq<u8>, q: int, to: int)
    requires occ(bytes, lit, q, to),
    ensures pre4(bytes, q, lit),
{
    assert forall|k: int| 0 <= k < lit.len() && k < 4 implies #[trigger] bytes[q + k] == lit[k] by {}
}

/// A narrower end keeps no occurrence out; occurrences need the whole literal before the end.
pub proof fn lemma_occ_end(bytes: Seq<u8>, lit: Seq<u8>, q: int, to: int, to2: int)
    requires occ(bytes, lit, q, to), q + lit.len() <= to2 <= bytes.len(),
    ensures occ(bytes, lit, q, to2),
{
}

/// `x & 0xff == x` and `x & 0 == 0`.
proof fn lemma_mask(b: u8)
    ensures b & 0xffu8 == b, b & 0u8 == 0u8,
{
    assert(b & 0xffu8 == b && b & 0u8 == 0u8) by (bit_vector);
}

/// The OR of bytes is ASCII exactly when both are (used by the ASCII test of a run of rows).
pub proof fn lemma_or_ascii(a: u8, b: u8)
    ensures ((a | b) < 0x80u8) == (a < 0x80u8 && b < 0x80u8),
{
    assert(((a | b) < 0x80u8) == (a < 0x80u8 && b < 0x80u8)) by (bit_vector);
}

/// One masked comparison holds at an occurrence of the prefix.
proof fn lemma_flag(x: u8, k: u8, c: u8, lit: Seq<u8>, i: int)
    requires
        1 <= i < 4,
        k == (if lit.len() > i { 0xffu8 } else { 0u8 }),
        c == (if lit.len() > i { lit[i] } else { 0u8 }),
        lit.len() > i ==> x == lit[i],
    ensures (x & k) == c,
{
    lemma_mask(x);
}

/// Whether some position of the window `p .. p + 64` (three more bytes are read) starts with the literal's prefix:
/// `false` means none does. A branch-free OR over the window (it vectorizes); the cheap test of every window.
pub fn window_any(bytes: &[u8], p: usize, pf: &Prefix, Ghost(lit): Ghost<Seq<u8>>) -> (r: bool)
    requires p + 67 <= bytes@.len(), prefix_ok(*pf, lit),
    ensures !r ==> forall|q: int| p <= q < p + 64 ==> !#[trigger] pre4(bytes@, q, lit),
    no_unwind
{
    let (_, tail) = bytes.split_at(p);
    let (blk, _) = tail.split_at(67);
    assert(blk@ =~= bytes@.subrange(p as int, p + 67));
    let c0 = pf.c0;
    let c1 = pf.c1;
    let c2 = pf.c2;
    let c3 = pf.c3;
    let k1 = pf.k1;
    let k2 = pf.k2;
    let k3 = pf.k3;
    let mut any: u8 = 0;
    let mut j: usize = 0;
    while j < 64
        invariant
            j <= 64, p + 67 <= bytes@.len(), blk@ == bytes@.subrange(p as int, p + 67), prefix_ok(*pf, lit),
            c0 == pf.c0, c1 == pf.c1, c2 == pf.c2, c3 == pf.c3, k1 == pf.k1, k2 == pf.k2, k3 == pf.k3,
            any == 0u8 ==> forall|q: int| p <= q < p + j ==> !#[trigger] pre4(bytes@, q, lit),
        decreases 64 - j,
    {
        let f0: u8 = if blk[j] == c0 { 1 } else { 0 };
        let f1: u8 = if (blk[j + 1] & k1) == c1 { 1 } else { 0 };
        let f2: u8 = if (blk[j + 2] & k2) == c2 { 1 } else { 0 };
        let f3: u8 = if (blk[j + 3] & k3) == c3 { 1 } else { 0 };
        let t: u8 = f0 & f1 & f2 & f3;
        proof {
            if pre4(bytes@, p + j, lit) {
                lemma_flags_one(bytes@, blk@, p as int, j as int, lit, *pf, f0, f1, f2, f3);
            }
            lemma_or_zero(any, t);
        }
        any = any | t;
        j = j + 1;
    }
    any != 0u8
}

/// The four 0/1 flags of position `p + j` are all 1 when the literal's prefix starts there.
proof fn lemma_flags_one(bytes: Seq<u8>, blk: Seq<u8>, p: int, j: int, lit: Seq<u8>, pf: Prefix, f0: u8, f1: u8, f2: u8, f3: u8)
    requires
        0 <= j < 64, p >= 0, p + 67 <= bytes.len(), blk == bytes.subrange(p, p + 67), prefix_ok(pf, lit),
        f0 == (if blk[j] == pf.c0 { 1u8 } else { 0u8 }),
        f1 == (if (blk[j + 1] & pf.k1) == pf.c1 { 1u8 } else { 0u8 }),
        f2 == (if (blk[j + 2] & pf.k2) == pf.c2 { 1u8 } else { 0u8 }),
        f3 == (if (blk[j + 3] & pf.k3) == pf.c3 { 1u8 } else { 0u8 }),
        pre4(bytes, p + j, lit),
    ensures f0 == 1u8 && f1 == 1u8 && f2 == 1u8 && f3 == 1u8, (f0 & f1 & f2 & f3) == 1u8,
{
    let q = p + j;
    assert(blk[j] == bytes[q] && blk[j + 1] == bytes[q + 1] && blk[j + 2] == bytes[q + 2] && blk[j + 3] == bytes[q + 3]);
    assert(bytes[q + 0] == lit[0]);
    if lit.len() > 1 { assert(bytes[q + 1] == lit[1]); }
    if lit.len() > 2 { assert(bytes[q + 2] == lit[2]); }
    if lit.len() > 3 { assert(bytes[q + 3] == lit[3]); }
    lemma_flag(blk[j + 1], pf.k1, pf.c1, lit, 1);
    lemma_flag(blk[j + 2], pf.k2, pf.c2, lit, 2);
    lemma_flag(blk[j + 3], pf.k3, pf.c3, lit, 3);
    assert((1u8 & 1u8 & 1u8 & 1u8) == 1u8) by (bit_vector);
}

/// OR with a flag keeps "zero only if both are zero".
proof fn lemma_or_zero(a: u8, b: u8)
    ensures ((a | b) == 0u8) == (a == 0u8 && b == 0u8),
{
    assert(((a | b) == 0u8) == (a == 0u8 && b == 0u8)) by (bit_vector);
}

/// Window `p .. p + 64` (three more bytes are read): the first position `j < 64` whose bytes start with the
/// literal's prefix (64 when there is none).
pub fn window_first(bytes: &[u8], p: usize, pf: &Prefix, Ghost(lit): Ghost<Seq<u8>>) -> (j: usize)
    requires p + 67 <= bytes@.len(), prefix_ok(*pf, lit),
    ensures
        j <= 64,
        forall|q: int| p <= q < p + j ==> !#[trigger] pre4(bytes@, q, lit),
    no_unwind
{
    let (_, tail) = bytes.split_at(p);
    let (blk, _) = tail.split_at(67);
    assert(blk@ =~= bytes@.subrange(p as int, p + 67));
    let c0 = pf.c0;
    let c1 = pf.c1;
    let c2 = pf.c2;
    let c3 = pf.c3;
    let k1 = pf.k1;
    let k2 = pf.k2;
    let k3 = pf.k3;
    let mut best: u8 = 64;
    let mut j: usize = 0;
    while j < 64
        invariant
            j <= 64, p + 67 <= bytes@.len(), blk@ == bytes@.subrange(p as int, p + 67), prefix_ok(*pf, lit),
            c0 == pf.c0, c1 == pf.c1, c2 == pf.c2, c3 == pf.c3, k1 == pf.k1, k2 == pf.k2, k3 == pf.k3,
            best <= 64,
            forall|q: int| p <= q < p + j && q < p + best ==> !#[trigger] pre4(bytes@, q, lit),
            best < 64 ==> best < j,
        decreases 64 - j,
    {
        // one 0/1 flag per compared byte (branch-free, so the loop vectorizes)
        let f0: u8 = if blk[j] == c0 { 1 } else { 0 };
        let f1: u8 = if (blk[j + 1] & k1) == c1 { 1 } else { 0 };
        let f2: u8 = if (blk[j + 2] & k2) == c2 { 1 } else { 0 };
        let f3: u8 = if (blk[j + 3] & k3) == c3 { 1 } else { 0 };
        let v: u8 = if (f0 & f1 & f2 & f3) == 1u8 { j as u8 } else { 64u8 };
        proof {
            if pre4(bytes@, p + j, lit) {
                lemma_flags_one(bytes@, blk@, p as int, j as int, lit, *pf, f0, f1, f2, f3);
            }
        }
        best = if v < best { v } else { best };
        j = j + 1;
    }
    best as usize
}

/// After `k` matched bytes, a shift by `s` keeps them consistent: `lit[s .. k] == lit[0 .. k - s]`.
pub open spec fn fits(lit: Seq<u8>, k: int, s: int) -> bool {
    forall|i: int| 0 <= i < k - s ==> #[trigger] lit[s + i] == lit[i]
}

/// The shift table of `lit` for its first `sh.len()` matched lengths (at most `|lit|`): `sh[k]` (`k >= 1`) is the
/// least shift that fits `k` matched bytes (`k` minus the longest proper border of `lit[0 .. k]`, as in KMP).
pub open spec fn shifts_ok(lit: Seq<u8>, sh: Seq<usize>) -> bool {
    &&& sh.len() <= lit.len()
    &&& forall|k: int| #![trigger sh[k]] 1 <= k < sh.len() ==> {
        &&& 1 <= sh[k] <= k
        &&& fits(lit, k, sh[k] as int)
        &&& forall|t: int| 1 <= t < sh[k] ==> !#[trigger] fits(lit, k, t)
    }
}

/// A shift that fits `k` matched bytes fits `k - 1`.
proof fn lemma_fits_down(lit: Seq<u8>, k: int, s: int)
    requires fits(lit, k, s),
    ensures fits(lit, k - 1, s),
{
    assert forall|i: int| 0 <= i < k - 1 - s implies #[trigger] lit[s + i] == lit[i] by {
        assert(lit[s + i] == lit[i]);
    }
}

/// A shift that fits `k - 1` matched bytes fits `k` when the byte `k - 1` agrees with the byte `k - 1 - s`.
proof fn lemma_fits_up(lit: Seq<u8>, k: int, s: int)
    requires fits(lit, k - 1, s), 1 <= s < k <= lit.len(), lit[k - 1] == lit[k - 1 - s],
    ensures fits(lit, k, s),
{
    assert forall|i: int| 0 <= i < k - s implies #[trigger] lit[s + i] == lit[i] by {
        if i < k - 1 - s {
            assert(lit[s + i] == lit[i]);
        }
    }
}

/// Whether the shift `s` fits `k` matched bytes, and the byte comparisons done.
fn fits_at(lit: &Vec<u8>, k: usize, s: usize) -> (r: (bool, usize))
    requires 1 <= s <= k <= lit@.len(),
    ensures r.0 == fits(lit@, k as int, s as int), r.1 <= k,
    no_unwind
{
    let mut i: usize = 0;
    while i < k - s
        invariant 1 <= s <= k <= lit@.len(), i <= k - s,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] lit@[s + i2] == lit@[i2],
        decreases k - s - i,
    {
        if lit[s + i] != lit[i] {
            proof {
                assert(!(lit@[s + i] == lit@[i as int]));
            }
            return (false, i + 1);
        }
        i = i + 1;
    }
    (true, i)
}

/// The shift table of `lit` for as many matched lengths as about `budget` byte comparisons allow (at least the
/// lengths whose least shift extends the previous one), and the comparisons done. Its entry 0 is unused.
pub fn shifts_of(lit: &Vec<u8>, budget: usize) -> (r: (Vec<usize>, usize))
    ensures shifts_ok(lit@, r.0@),
{
    let m = lit.len();
    let mut sh: Vec<usize> = Vec::new();
    if m == 0 {
        return (sh, 0);
    }
    sh.push(1);
    let mut s: usize = 1;
    let mut k: usize = 1;
    let mut work: usize = 0;
    // `s` is the least shift that fits `k - 1` matched bytes
    while k < m && work < budget
        invariant
            1 <= k <= m, m == lit@.len(), sh@.len() == k, shifts_ok(lit@, sh@), 1 <= s <= k,
            fits(lit@, k - 1, s as int),
            forall|t: int| 1 <= t < s ==> !#[trigger] fits(lit@, k - 1, t),
        decreases m - k,
    {
        let ghost lv = lit@;
        let ghost s0 = s as int;
        proof {
            assert forall|t: int| 1 <= t < s0 implies !#[trigger] fits(lv, k as int, t) by {
                if fits(lv, k as int, t) { lemma_fits_down(lv, k as int, t); }
            }
        }
        if s < k && lit[k - 1] != lit[k - 1 - s] {
            proof {
                let i = k - 1 - s;
                assert(!(lv[s + i] == lv[i]));
            }
            s = s + 1;
            loop
                invariant
                    1 <= s0 < s <= k < m, m == lv.len(), lv == lit@,
                    forall|t: int| 1 <= t < s ==> !#[trigger] fits(lv, k as int, t),
                ensures
                    1 <= s <= k, fits(lv, k as int, s as int),
                    forall|t: int| 1 <= t < s ==> !#[trigger] fits(lv, k as int, t),
                decreases k - s,
            {
                if s == k {
                    proof {
                        assert forall|i: int| 0 <= i < k - s implies #[trigger] lv[s + i] == lv[i] by {}
                    }
                    break;
                }
                let (ok, w) = fits_at(lit, k, s);
                work = if w > usize::MAX - work { usize::MAX } else { work + w };
                if ok {
                    break;
                }
                s = s + 1;
            }
        } else {
            proof {
                if s < k {
                    lemma_fits_up(lv, k as int, s as int);
                } else {
                    assert forall|i: int| 0 <= i < k - s implies #[trigger] lv[s + i] == lv[i] by {}
                }
            }
        }
        assert(fits(lv, k as int, s as int));
        let ghost sh0 = sh@;
        sh.push(s);
        proof {
            assert forall|k2: int| #![trigger sh@[k2]] 1 <= k2 < sh@.len() implies {
                &&& 1 <= sh@[k2] <= k2
                &&& fits(lv, k2, sh@[k2] as int)
                &&& forall|t: int| 1 <= t < sh@[k2] ==> !#[trigger] fits(lv, k2, t)
            } by {
                if k2 < k { assert(sh@[k2] == sh0[k2]); }
            }
        }
        k = k + 1;
    }
    (sh, work)
}

/// Byte comparisons allowed for the shift tables of one pattern (beyond it, tables stop short: see `find_first`).
pub const SHIFT_WORK: usize = 1 << 24;

/// The shift tables of the literals `lits`, within `SHIFT_WORK` comparisons together.
pub fn shift_tables(lits: &Vec<Vec<u8>>) -> (shs: Vec<Vec<usize>>)
    ensures
        shs@.len() == lits@.len(),
        forall|k: int| #![trigger shs@[k]] 0 <= k < lits@.len() ==> shifts_ok(lits@[k]@, shs@[k]@),
{
    let n = lits.len();
    let mut shs: Vec<Vec<usize>> = Vec::new();
    let mut left: usize = SHIFT_WORK;
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n, n == lits@.len(), shs@.len() == k,
            forall|k2: int| #![trigger shs@[k2]] 0 <= k2 < k ==> shifts_ok(lits@[k2]@, shs@[k2]@),
        decreases n - k,
    {
        let (sh, w) = shifts_of(&lits[k], left);
        left = if w >= left { 0 } else { left - w };
        let ghost s0 = shs@;
        shs.push(sh);
        proof {
            assert forall|k2: int| #![trigger shs@[k2]] 0 <= k2 < k + 1 implies shifts_ok(lits@[k2]@, shs@[k2]@) by {
                if k2 < k { assert(shs@[k2] == s0[k2]); }
            }
        }
        k = k + 1;
    }
    shs
}

/// A mismatch after `k` matched bytes at `q`: no occurrence starts in `[q, q + s)` for the least fitting shift `s`,
/// and the bytes from `q + s` agree with the literal's first `k - s` bytes.
proof fn lemma_shift(bytes: Seq<u8>, lit: Seq<u8>, from: int, q: int, k: int, s: int, to: int)
    requires
        from <= q, 0 <= k < lit.len(), q + lit.len() <= to <= bytes.len(),
        forall|i: int| 0 <= i < k ==> #[trigger] bytes[q + i] == lit[i],
        bytes[q + k] != lit[k],
        1 <= s <= k || (s == 1 && k == 0),
        k >= 1 ==> fits(lit, k, s),
        forall|t: int| 1 <= t < s ==> !#[trigger] fits(lit, k, t),
        no_occ(bytes, lit, from, q, to),
    ensures
        no_occ(bytes, lit, from, q + s, to),
        forall|i: int| 0 <= i < k - s ==> #[trigger] bytes[q + s + i] == lit[i],
{
    assert forall|t: int| from <= t < q + s implies !#[trigger] occ(bytes, lit, t, to) by {
        if t >= q && occ(bytes, lit, t, to) {
            if t == q {
                assert(bytes[q + k] == lit[k]);
            } else {
                let d = t - q;
                assert forall|i: int| 0 <= i < k - d implies #[trigger] lit[d + i] == lit[i] by {
                    assert(bytes[q + (d + i)] == lit[d + i]);
                    assert(bytes[t + i] == lit[i]);
                }
                assert(fits(lit, k, d));
            }
        }
    }
    assert forall|i: int| 0 <= i < k - s implies #[trigger] bytes[q + s + i] == lit[i] by {
        assert(bytes[q + (s + i)] == lit[s + i]);
        assert(lit[s + i] == lit[i]);
    }
}

/// The first occurrence of `lit` (`m` bytes, prefix pattern `pf`, shift table `sh`) starting in `[from, to)` and
/// ending at or before `to`: `Some(q)` with no occurrence in `[from, q)`, or `None` when there is none. Candidate
/// starts come from windows of 64 positions; after a partial match of `k` bytes the search moves by the table's
/// shift and keeps the `k - shift` bytes that still agree, so each byte is compared a bounded number of times
/// (when `k` lies beyond the table, it moves by one and compares again).
pub fn find_first(bytes: &[u8], nbytes: usize, from: usize, to: usize, lit: &Vec<u8>, m: usize, pf: &Prefix,
    sh: &Vec<usize>) -> (r: Option<usize>)
    requires
        from <= to <= nbytes, nbytes == bytes@.len(), m == lit@.len(), m >= 1, prefix_ok(*pf, lit@),
        shifts_ok(lit@, sh@),
    ensures
        match r {
            Some(q) => from <= q && occ(bytes@, lit@, q as int, to as int)
                && no_occ(bytes@, lit@, from as int, q as int, to as int),
            None => no_occ(bytes@, lit@, from as int, to as int, to as int),
        },
    no_unwind
{
    let ghost bv = bytes@;
    let ghost lv = lit@;
    let nsh = sh.len();
    let mut q = from;
    // bytes `q .. q + k` agree with the literal
    let mut k: usize = 0;
    // the literal often starts right at `from` (a hit of its prefix): compare there before scanning windows
    let mut direct = true;
    while to - q >= m
        invariant
            from <= q <= to <= nbytes, nbytes == bv.len(), bv == bytes@, lv == lit@, m == lv.len(), m >= 1,
            prefix_ok(*pf, lv), shifts_ok(lv, sh@), nsh == sh@.len(),
            k < m,
            forall|i: int| 0 <= i < k ==> #[trigger] bv[q + i] == lv[i],
            no_occ(bv, lv, from as int, q as int, to as int),
        decreases to - q,
    {
        let mut cand = true;
        if k == 0 && !direct && nbytes - q >= 67 {
            let j = if window_any(bytes, q, pf, Ghost(lv)) { window_first(bytes, q, pf, Ghost(lv)) } else { 64 };
            proof {
                assert forall|t: int| from <= t < q + j implies !#[trigger] occ(bv, lv, t, to as int) by {
                    if t >= q {
                        if occ(bv, lv, t, to as int) { lemma_occ_pre4(bv, lv, t, to as int); }
                    }
                }
            }
            if j == 64 {
                let q2 = if to - q >= 64 { q + 64 } else { to };
                proof {
                    assert forall|t: int| from <= t < q2 implies !#[trigger] occ(bv, lv, t, to as int) by {
                        if t >= to { assert(t + m > to); }
                    }
                }
                q = q2;
                cand = false;
            } else {
                let q2 = q + j;
                if q2 >= to || to - q2 < m {
                    proof {
                        assert forall|t: int| from <= t < to implies !#[trigger] occ(bv, lv, t, to as int) by {
                            if t >= q2 { assert(t + m > to); }
                        }
                    }
                    return None;
                }
                q = q2;
            }
        }
        if cand {
            direct = false;
            // extend the agreeing bytes
            while k < m && bytes[q + k] == lit[k]
                invariant
                    from <= q, q + m <= to <= nbytes, nbytes == bv.len(), bv == bytes@, lv == lit@, m == lv.len(),
                    k <= m,
                    forall|i: int| 0 <= i < k ==> #[trigger] bv[q + i] == lv[i],
                decreases m - k,
            {
                k = k + 1;
            }
            if k == m {
                proof {
                    assert forall|i: int| 0 <= i < lv.len() implies #[trigger] bv[q + i] == lv[i] by {}
                }
                return Some(q);
            }
            let s = if k == 0 || k >= nsh { 1 } else { sh[k] };
            assert(k == 0 || k >= nsh || (s == sh@[k as int] && 1 <= sh@[k as int] <= k));
            proof {
                if k >= 1 && k < nsh {
                    assert(sh@[k as int] == s);
                    lemma_shift(bv, lv, from as int, q as int, k as int, s as int, to as int);
                } else if k == 0 {
                    lemma_shift(bv, lv, from as int, q as int, 0, 1, to as int);
                } else {
                    // no table entry: move by one and drop the agreeing bytes
                    assert forall|t: int| from <= t < q + 1 implies !#[trigger] occ(bv, lv, t, to as int) by {
                        if t == q && occ(bv, lv, t, to as int) { assert(bv[q + k] == lv[k as int]); }
                    }
                }
            }
            if k == 0 || k >= nsh {
                k = 0;
            } else {
                k = k - s;
            }
            q = q + s;
            proof {
                if k > 0 {
                    assert forall|i: int| 0 <= i < k implies #[trigger] bv[q + i] == lv[i] by {
                        assert(bv[(q - s) + s + i] == lv[i]);
                    }
                }
            }
        }
    }
    proof {
        assert forall|t: int| from <= t < to implies !#[trigger] occ(bv, lv, t, to as int) by {
            if t >= q { assert(t + m > to); }
        }
    }
    None
}

} // verus!
