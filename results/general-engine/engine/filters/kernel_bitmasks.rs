//! 64-row pass masks of a whole kernel (`scan_kernels::Kern`) for scans over consecutive rows: per piece of up to 64 rows
//! from row `s`, one `u64` whose bit `q` tells whether the kernel is `True` on row `s + q` (`kmask_ok`).
//!
//! The kernel is evaluated under a `care` mask (the rows still undecided): a comparison of a 32-bit column with a
//! constant (`IntK`) and of two 32-bit columns (`IntCC`) compare a fixed window of 64 rows without a branch
//! (vectorized) and keep the cared rows; dictionary codes look their truth up per row; any other leaf is evaluated
//! per cared row only. AND evaluates its cheap side first and its other side only on the rows the first one passed;
//! OR evaluates its second side only on the rows the first one did not pass. `kmask_block` writes the passing rows of
//! `[b, e)` in increasing order (`scan_kernels::filt`), skipping a piece without passing rows whole.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::numeric::*;
use crate::gendb_entry::work::put;
use crate::agent::relations::inputs_and_tuples::NULL_ID;
use crate::agent::filters::scan_kernels::{
    Kern, kv, Leaf, has_like, ord_half, range_of, window32, win_ok, in_window, kern_wf, kern_true, filt, rng,
    lemma_rng_push, lemma_filt_push
};
use crate::agent::storage_access::typed_column_reads::NCol;
use crate::agent::support::bit_words::{mbit, low_bits, lemma_mbit_and, lemma_mbit_or, lemma_mbit_xor, lemma_mbit_zero};

verus! {

// ------------------------------------------------------------------------------------------- meaning

/// The kernel has no LIKE / SUBSTRING leaf and no NOT (its rows passing are combined from its leaves' passing rows).
pub open spec fn maskable(k: Kern) -> bool
    decreases k,
{
    match k {
        Kern::Leaf(l) => !(l is Like || l is SubK || l is SubIn),
        Kern::And(a, b) => maskable(*a) && maskable(*b),
        Kern::Or(a, b) => maskable(*a) && maskable(*b),
        Kern::Not(_) => false,
    }
}

pub open spec fn kmask_ok(m: u64, care: u64, k: Kern, s: int, len: int) -> bool {
    forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < len && mbit(care, q) && kv(k, s + q) == Truth::True)
}

pub fn kern_maskable(k: &Kern) -> (r: bool)
    ensures r == maskable(*k),
    decreases k,
    no_unwind
{
    match k {
        Kern::Leaf(l) => match l {
            Leaf::Like { .. } => false,
            Leaf::SubK { .. } => false,
            Leaf::SubIn { .. } => false,
            _ => true,
        },
        Kern::And(a, b) => kern_maskable(a) && kern_maskable(b),
        Kern::Or(a, b) => kern_maskable(a) && kern_maskable(b),
        Kern::Not(_) => false,
    }
}

pub proof fn lemma_maskable_plain(k: Kern)
    requires maskable(k),
    ensures !has_like(k),
    decreases k,
{
    match k {
        Kern::Leaf(l) => {},
        Kern::And(a, b) => {
            lemma_maskable_plain(*a);
            lemma_maskable_plain(*b);
        },
        Kern::Or(a, b) => {
            lemma_maskable_plain(*a);
            lemma_maskable_plain(*b);
        },
        Kern::Not(_) => {},
    }
}

/// The kernel is evaluated by window compares and code lookups only (no per-row leaf evaluation).
fn kern_cheap(k: &Kern) -> (r: bool)
    decreases k,
    no_unwind
{
    match k {
        Kern::Leaf(l) => match l {
            Leaf::IntK { col: NCol::I32(_), .. } => true,
            Leaf::IntCC { x: NCol::I32(_), y: NCol::I32(_), .. } => true,
            Leaf::Codes { .. } => true,
            Leaf::Const(_) => true,
            Leaf::Nk(x) => crate::agent::filters::nullable_kernel_leaves::nleaf_cheap(x),
            _ => false,
        },
        Kern::And(a, b) => kern_cheap(a) && kern_cheap(b),
        Kern::Or(a, b) => kern_cheap(a) && kern_cheap(b),
        Kern::Not(_) => false,
    }
}

// ------------------------------------------------------------------------------------------- bits

pub proof fn lemma_set(m0: u64, j: u64, p: bool, q: u64)
    requires j < 64, q < 64,
    ensures mbit(m0 | ((if p { 1u64 } else { 0u64 }) << j), q as int) == (mbit(m0, q as int) || (q == j && p)),
{
    if p {
        lemma_mbit_or(m0, j, q);
    } else {
        assert(m0 | (0u64 << j) == m0) by (bit_vector);
    }
}

proof fn lemma_bits_or(x: u64, y: u64, c: u64)
    requires c < 64,
    ensures mbit(x | y, c as int) == (mbit(x, c as int) || mbit(y, c as int)),
{
    assert((((x | y) >> c) & 1u64 == 1u64) == (((x >> c) & 1u64 == 1u64) || ((y >> c) & 1u64 == 1u64))) by (bit_vector)
        requires c < 64;
}

// ------------------------------------------------------------------------------------------- window compares

pub fn intk_mask32(op: CmpOp, v: &'static [i32], c: i128, half: bool, s: usize) -> (m: u64)
    requires s + 64 <= v@.len(), s + 64 <= usize::MAX,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == cmp_holds(op, ord_half(v@[s + q] as int, c as int, half)),
    no_unwind
{
    let (lo, hi, inv) = range_of(op, c, half);
    let (l, wd) = window32(lo, hi);
    let (h, _) = v.split_at(s + 64);
    let (_, piece) = h.split_at(s);
    let mut m: u64 = 0;
    let mut j: usize = 0;
    proof {
        assert forall|q: int| 0 <= q < 64 implies !#[trigger] mbit(m, q) by {
            lemma_mbit_zero(q as u64);
        }
    }
    while j < 64
        invariant
            piece@ == v@.subrange(s as int, s + 64),
            s + 64 <= v@.len(),
            j <= 64,
            -2147483649 <= l <= 2147483648,
            wd <= 0x1_0000_0001,
            forall|x: int| -2147483648 <= x <= 2147483647 ==> #[trigger] win_ok(l as int, wd as int, lo as int, hi as int, x),
            forall|x: i128| #[trigger] cmp_holds(op, ord_half(x as int, c as int, half)) == ((lo <= x && x <= hi) != inv),
            forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && cmp_holds(op, ord_half(piece@[q] as int, c as int, half))),
        decreases 64 - j,
    {
        let x = piece[j] as i64;
        let p = in_window(x, l, wd) != inv;
        proof {
            assert(win_ok(l as int, wd as int, lo as int, hi as int, x as int));
            let xi = piece@[j as int] as i128;
            assert(cmp_holds(op, ord_half(xi as int, c as int, half)) == ((lo <= xi && xi <= hi) != inv));
            assert(p == cmp_holds(op, ord_half(piece@[j as int] as int, c as int, half)));
        }
        let ghost m0 = m;
        m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q)
                == (q < j + 1 && cmp_holds(op, ord_half(piece@[q] as int, c as int, half))) by {
                lemma_set(m0, j as u64, p, q as u64);
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == cmp_holds(op, ord_half(v@[s + q] as int, c as int, half)) by {
            assert(piece@[q] == v@[s + q]);
        }
    }
    m
}

/// `(lo, hi, inv)` (`lo <= hi`) with `cmp_holds(op, sign(d))` iff `(lo <= d <= hi) != inv` for every `i64` `d`.
fn cc_range(op: CmpOp) -> (r: (i64, i64, bool))
    ensures
        r.0 <= r.1,
        forall|d: int| i64::MIN <= d <= i64::MAX ==> #[trigger] cmp_holds(op, sign(d)) == ((r.0 <= d && d <= r.1) != r.2),
    no_unwind
{
    match op {
        CmpOp::Eq => (0, 0, false),
        CmpOp::Ne => (0, 0, true),
        CmpOp::Lt => (i64::MIN, -1, false),
        CmpOp::Le => (i64::MIN, 0, false),
        CmpOp::Gt => (1, i64::MAX, false),
        CmpOp::Ge => (0, i64::MAX, false),
    }
}

fn intcc_mask32(op: CmpOp, u: &'static [i32], w: &'static [i32], s: usize) -> (m: u64)
    requires s + 64 <= u@.len(), s + 64 <= w@.len(), s + 64 <= usize::MAX,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == cmp_holds(op, sign(u@[s + q] as int - w@[s + q] as int)),
    no_unwind
{
    let (lo, hi, inv) = cc_range(op);
    let (hu, _) = u.split_at(s + 64);
    let (_, pu) = hu.split_at(s);
    let (hw, _) = w.split_at(s + 64);
    let (_, pw) = hw.split_at(s);
    let mut m: u64 = 0;
    let mut j: usize = 0;
    proof {
        assert forall|q: int| 0 <= q < 64 implies !#[trigger] mbit(m, q) by {
            lemma_mbit_zero(q as u64);
        }
    }
    while j < 64
        invariant
            s + 64 <= u@.len(),
            s + 64 <= w@.len(),
            pu@ == u@.subrange(s as int, s + 64),
            pw@ == w@.subrange(s as int, s + 64),
            j <= 64,
            lo <= hi,
            forall|d: int| i64::MIN <= d <= i64::MAX ==> #[trigger] cmp_holds(op, sign(d)) == ((lo <= d && d <= hi) != inv),
            forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && cmp_holds(op, sign(pu@[q] as int - pw@[q] as int))),
        decreases 64 - j,
    {
        let d = pu[j] as i64 - pw[j] as i64;
        let p = ((lo <= d) == (d <= hi)) != inv;
        proof {
            assert(cmp_holds(op, sign(d as int)) == ((lo <= d && d <= hi) != inv));
        }
        let ghost m0 = m;
        m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q)
                == (q < j + 1 && cmp_holds(op, sign(pu@[q] as int - pw@[q] as int))) by {
                lemma_set(m0, j as u64, p, q as u64);
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == cmp_holds(op, sign(u@[s + q] as int - w@[s + q] as int)) by {
            assert(pu@[q] == u@[s + q]);
            assert(pw@[q] == w@[s + q]);
        }
    }
    m
}

fn codes_mask(codes: &'static [u8], tab: &Vec<Truth>, s: usize) -> (m: u64)
    requires s + 64 <= codes@.len(), forall|j: int| 0 <= j < codes@.len() ==> (#[trigger] codes@[j] as int) < tab@.len(),
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (tab@[codes@[s + q] as int] == Truth::True),
    no_unwind
{
    let mut m: u64 = 0;
    let mut j: usize = 0;
    proof {
        assert forall|q: int| 0 <= q < 64 implies !#[trigger] mbit(m, q) by {
            lemma_mbit_zero(q as u64);
        }
    }
    while j < 64
        invariant
            s + 64 <= codes@.len(),
            forall|j: int| 0 <= j < codes@.len() ==> (#[trigger] codes@[j] as int) < tab@.len(),
            j <= 64,
            forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && tab@[codes@[s + q] as int] == Truth::True),
        decreases 64 - j,
    {
        let t = tab[codes[s + j] as usize];
        let p = match t {
            Truth::True => true,
            _ => false,
        };
        let ghost m0 = m;
        m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < j + 1 && tab@[codes@[s + q] as int] == Truth::True) by {
                lemma_set(m0, j as u64, p, q as u64);
            }
        }
        j = j + 1;
    }
    m
}

/// The cared rows on which the kernel is `True`, one row at a time.
fn rows_mask(k: &Kern, n: usize, s: usize, len: usize, care: u64) -> (m: u64)
    requires kern_wf(*k, n as nat), !has_like(*k), 1 <= len <= 64, s + len <= n,
    ensures kmask_ok(m, care, *k, s as int, len as int),
    no_unwind
{
    let mut m: u64 = 0;
    let mut j: usize = 0;
    proof {
        assert forall|q: int| 0 <= q < 64 implies !#[trigger] mbit(m, q) by {
            lemma_mbit_zero(q as u64);
        }
    }
    while j < len
        invariant
            kern_wf(*k, n as nat), !has_like(*k), 1 <= len <= 64, s + len <= n,
            j <= len,
            forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && mbit(care, q) && kv(*k, s + q) == Truth::True),
        decreases len - j,
    {
        let p = if (care >> (j as u64)) & 1u64 == 1u64 { kern_true(k, s + j, Ghost(n as nat)) } else { false };
        let ghost m0 = m;
        m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < j + 1 && mbit(care, q) && kv(*k, s + q) == Truth::True) by {
                lemma_set(m0, j as u64, p, q as u64);
            }
        }
        j = j + 1;
    }
    m
}

// ------------------------------------------------------------------------------------------- kernels

#[verifier::spinoff_prover]
fn leaf_kmask(k: &Kern, n: usize, s: usize, len: usize, care: u64) -> (m: u64)
    requires kern_wf(*k, n as nat), *k is Leaf, !has_like(*k), 1 <= len <= 64, s + len <= n,
    ensures kmask_ok(m, care, *k, s as int, len as int),
    no_unwind
{
    let l = match k {
        Kern::Leaf(l) => l,
        _ => { return 0; },
    };
    if len == 64 {
        match l {
            Leaf::IntK { op, col: NCol::I32(v), c, half } => {
                let w = intk_mask32(*op, *v, *c, *half, s);
                let m = w & care;
                proof {
                    assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q)
                        == (q < len && mbit(care, q) && kv(*k, s + q) == Truth::True) by {
                        lemma_mbit_and(w, care, q as u64);
                    }
                }
                m
            },
            Leaf::IntCC { op, x: NCol::I32(u), y: NCol::I32(v) } => {
                let w = intcc_mask32(*op, *u, *v, s);
                let m = w & care;
                proof {
                    assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q)
                        == (q < len && mbit(care, q) && kv(*k, s + q) == Truth::True) by {
                        lemma_mbit_and(w, care, q as u64);
                    }
                }
                m
            },
            Leaf::Codes { codes, tab } => {
                let w = codes_mask(*codes, tab, s);
                let m = w & care;
                proof {
                    assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q)
                        == (q < len && mbit(care, q) && kv(*k, s + q) == Truth::True) by {
                        lemma_mbit_and(w, care, q as u64);
                    }
                }
                m
            },
            Leaf::Nk(x) => {
                // dictionary codes / validity bytes: window compares
                let m = crate::agent::filters::nullable_kernel_leaves::nleaf_mask(x, n, s, care);
                proof {
                    assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q)
                        == (q < len && mbit(care, q) && kv(*k, s + q) == Truth::True) by {
                    }
                }
                m
            },
            _ => rows_mask(k, n, s, len, care),
        }
    } else {
        rows_mask(k, n, s, len, care)
    }
}

#[verifier::spinoff_prover]
pub fn kmask(k: &Kern, n: usize, s: usize, len: usize, care: u64) -> (m: u64)
    requires kern_wf(*k, n as nat), maskable(*k), 1 <= len <= 64, s + len <= n,
    ensures kmask_ok(m, care, *k, s as int, len as int),
    decreases k,
    no_unwind
{
    proof {
        lemma_maskable_plain(*k);
    }
    match k {
        Kern::Leaf(_) => leaf_kmask(k, n, s, len, care),
        Kern::And(a, b) => {
            // the cheap side first; the other side only on the rows it passed
            if !kern_cheap(a) && kern_cheap(b) {
                let mx = kmask(b, n, s, len, care);
                let my = if mx == 0 { 0u64 } else { kmask(a, n, s, len, mx) };
                proof {
                    assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(my, q)
                        == (q < len && mbit(care, q) && kv(*k, s + q) == Truth::True) by {
                        if mx == 0 {
                            lemma_mbit_zero(q as u64);
                            assert(!mbit(mx, q));
                        }
                    }
                }
                my
            } else {
                let mx = kmask(a, n, s, len, care);
                let my = if mx == 0 { 0u64 } else { kmask(b, n, s, len, mx) };
                proof {
                    assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(my, q)
                        == (q < len && mbit(care, q) && kv(*k, s + q) == Truth::True) by {
                        if mx == 0 {
                            lemma_mbit_zero(q as u64);
                            assert(!mbit(mx, q));
                        }
                    }
                }
                my
            }
        },
        Kern::Or(a, b) => {
            let ma = kmask(a, n, s, len, care);
            let rest = care & (ma ^ 0xffff_ffff_ffff_ffffu64);
            let mb = if rest == 0 { 0u64 } else { kmask(b, n, s, len, rest) };
            let m = ma | mb;
            proof {
                assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q)
                    == (q < len && mbit(care, q) && kv(*k, s + q) == Truth::True) by {
                    let c = q as u64;
                    assert(((0xffff_ffff_ffff_ffffu64 >> c) & 1u64 == 1u64)) by (bit_vector) requires c < 64;
                    lemma_mbit_and(care, ma ^ 0xffff_ffff_ffff_ffffu64, c);
                    lemma_mbit_xor(ma, 0xffff_ffff_ffff_ffffu64, c);
                    assert(mbit(rest, q) == (mbit(care, q) && !mbit(ma, q)));
                    lemma_bits_or(ma, mb, c);
                    if rest == 0 {
                        lemma_mbit_zero(c);
                        assert(!mbit(rest, q));
                        assert(!mbit(mb, q));
                    } else {
                        assert(mbit(mb, q) == (q < len && mbit(rest, q) && kv(**b, s + q) == Truth::True));
                    }
                    assert(mbit(ma, q) == (q < len && mbit(care, q) && kv(**a, s + q) == Truth::True));
                }
            }
            m
        },
        Kern::Not(_) => 0,
    }
}

// ------------------------------------------------------------------------------------------- blocks

proof fn lemma_none_pass(k: Kern, b: int, s: int, len: int)
    requires 0 <= b <= s, 0 <= len, s + len <= NULL_ID,
        forall|q: int| 0 <= q < len ==> #[trigger] kv(k, s + q) != Truth::True,
    ensures filt(k, rng(b, s + len)) == filt(k, rng(b, s)),
    decreases len,
{
    if len > 0 {
        lemma_none_pass(k, b, s, len - 1);
        lemma_rng_push(b, s + len - 1);
        lemma_filt_push(k, rng(b, s + len - 1), (s + len - 1) as u32);
        assert(kv(k, s + (len - 1)) != Truth::True);
    }
}

/// The rows of `[b, e)` on which the kernel is `True`, in increasing order, written to `out[a .. a + c]` (no
/// allocation: usable in worker bodies).
pub fn kmask_block(k: &Kern, n: usize, b: usize, e: usize, out: &mut Vec<u32>, a: usize) -> (c: usize)
    requires
        kern_wf(*k, n as nat),
        maskable(*k),
        b <= e <= n,
        n < NULL_ID,
        a + (e - b) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        c <= e - b,
        final(out)@.subrange(0, a as int) == old(out)@.subrange(0, a as int),
        final(out)@.subrange(a as int, a + c) == filt(*k, rng(b as int, e as int)),
    no_unwind
{
    let ghost o0 = out@;
    let _ol = out.len();
    let mut w: usize = 0;
    let mut s: usize = b;
    proof {
        assert(rng(b as int, b as int) =~= Seq::<u32>::empty());
        assert(out@.subrange(a as int, a as int) =~= Seq::<u32>::empty());
    }
    while s < e
        invariant
            kern_wf(*k, n as nat),
            maskable(*k),
            b <= s <= e,
            e <= n,
            n < NULL_ID,
            w <= s - b,
            a + (e - b) <= out@.len(),
            out@.len() == o0.len(),
            _ol == o0.len(),
            o0 == old(out)@,
            out@.subrange(0, a as int) == o0.subrange(0, a as int),
            out@.subrange(a as int, a + w) == filt(*k, rng(b as int, s as int)),
        decreases e - s,
    {
        let len = if e - s < 64 { e - s } else { 64 };
        let care = low_bits(len);
        let m = kmask(k, n, s, len, care);
        if m == 0 {
            proof {
                assert forall|q: int| 0 <= q < len implies #[trigger] kv(*k, s + q) != Truth::True by {
                    lemma_mbit_zero(q as u64);
                    assert(!mbit(m, q));
                    assert(mbit(care, q));
                }
                lemma_none_pass(*k, b as int, s as int, len as int);
            }
        } else {
            let mut j: usize = 0;
            while j < len
                invariant
                    b <= s, s + len <= e, e <= n, n < NULL_ID,
                    1 <= len <= 64,
                    kmask_ok(m, care, *k, s as int, len as int),
                    forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(care, q) == (q < len),
                    j <= len,
                    w <= s + j - b,
                    a + (e - b) <= out@.len(),
                    out@.len() == o0.len(),
                    _ol == o0.len(),
                    out@.subrange(0, a as int) == o0.subrange(0, a as int),
                    out@.subrange(a as int, a + w) == filt(*k, rng(b as int, s + j)),
                decreases len - j,
            {
                let ghost sb = out@;
                put(out, a + w, (s + j) as u32);
                let pass = (m >> (j as u64)) & 1u64 == 1u64;
                proof {
                    let x = (s + j) as u32;
                    assert(mbit(m, j as int) == pass);
                    assert(pass == (kv(*k, x as int) == Truth::True));
                    lemma_rng_push(b as int, s + j);
                    lemma_filt_push(*k, rng(b as int, s + j), x);
                    if pass {
                        assert(out@.subrange(a as int, a + w + 1) =~= sb.subrange(a as int, a + w).push(x));
                    } else {
                        assert(out@.subrange(a as int, a + w) =~= sb.subrange(a as int, a + w));
                    }
                    assert(out@.subrange(0, a as int) =~= sb.subrange(0, a as int));
                }
                w = w + if pass { 1usize } else { 0usize };
                j = j + 1;
            }
        }
        s = s + len;
    }
    w
}

} // verus!
