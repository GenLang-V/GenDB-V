//! Kernel leaves (`scan_kernels::Leaf::Nk`) over the column layouts that hold NULLs: a sorted-dictionary text column
//! (`TCol::Dk`: codes of any width, the NULL code is the entry count) and a nullable flat column (`TCol::Nul`:
//! validity bytes). A comparison or an OR of comparisons (IN list) of a dictionary column with constants is resolved
//! against the dictionary once (`DkR`: a code range or its complement; `DkTab`: a truth per code); a comparison of a
//! nullable integer-family column is the integer comparison of its slice guarded by the validity (`NulK`);
//! `IS [NOT] NULL` reads the validity (`NulIs`) or the NULL code (`DkR`). A NULL row is never `True` for a
//! comparison (`Unknown`, Kleene logic; `nleaf_neg` keeps it `Unknown`). Per row: `nleaf_eval` (`no_unwind`); per
//! 64-row window: `nleaf_mask` (branch-free compares of the codes or validity bytes, for `kernel_bitmasks`).
//! `nlv` / `nleaf_wf` are opaque so proofs over the other leaves do not unfold them.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::numeric::*;
use crate::agent::storage_access::base_tables::{Codes, codes_len, codes_at, codes_get, codes_copy};
use crate::agent::filters::scan_kernels::{
    ord_half, ord_exec, icol_get, holds, tr, t_not
};
use crate::agent::filters::kernel_bitmasks::{intk_mask32, lemma_set};
use crate::agent::storage_access::typed_column_reads::{NCol, ncol_len, ncol_val, ncol_copy};
use crate::agent::support::bit_words::{mbit, lemma_mbit_and, lemma_mbit_xor, lemma_mbit_zero};

verus! {

/// A leaf over a column that holds NULLs.
pub enum NLeaf {
    /// Sorted-dictionary codes: `nt` on the NULL code `nc`, else whether the code lies in `[lo, hi)` (outside it
    /// when `neg`).
    DkR { codes: Codes, lo: u64, hi: u64, neg: bool, nc: u64, nt: Truth },
    /// Sorted-dictionary codes: a truth per code (the NULL code included).
    DkTab { codes: Codes, tab: Vec<Truth> },
    /// A nullable integer-family column: `Unknown` on a NULL row (`valid[j] == 0`), else the truth of the
    /// comparison of the slice's integer with the threshold (as `scan_kernels::Leaf::IntK`).
    NulK { op: CmpOp, col: NCol, valid: &'static [u8], c: i128, half: bool },
    /// `IS NULL` of a nullable column (`IS NOT NULL` when `neg`).
    NulIs { valid: &'static [u8], neg: bool },
}

pub open spec fn dkr_truth(x: int, lo: u64, hi: u64, neg: bool, nc: u64, nt: Truth) -> Truth {
    if x == nc as int { nt } else { truth_of((lo as int <= x && x < hi as int) != neg) }
}

/// Every slice of the leaf holds `n` rows (every code of a `DkTab` has a truth).
#[verifier::opaque]
pub open spec fn nleaf_wf(l: NLeaf, n: nat) -> bool {
    match l {
        NLeaf::DkR { codes, lo, hi, neg, nc, nt } => codes_len(codes) == n && lo <= hi && hi <= nc,
        NLeaf::DkTab { codes, tab } => codes_len(codes) == n
            && forall|j: int| 0 <= j < n ==> 0 <= #[trigger] codes_at(codes, j) < tab@.len(),
        NLeaf::NulK { op, col, valid, c, half } => ncol_len(col) == n && valid@.len() == n,
        NLeaf::NulIs { valid, neg } => valid@.len() == n,
    }
}

#[verifier::opaque]
pub open spec fn nlv(l: NLeaf, j: int) -> Truth {
    match l {
        NLeaf::DkR { codes, lo, hi, neg, nc, nt } => dkr_truth(codes_at(codes, j), lo, hi, neg, nc, nt),
        NLeaf::DkTab { codes, tab } => tab@[codes_at(codes, j)],
        NLeaf::NulK { op, col, valid, c, half } => if valid@[j] == 0 { Truth::Unknown }
            else { truth_of(cmp_holds(op, ord_half(ncol_val(col, j), c as int, half))) },
        NLeaf::NulIs { valid, neg } => truth_of((valid@[j] == 0) != neg),
    }
}

// ------------------------------------------------------------------------------------------- per row

/// The truth of the leaf on row `j` (`no_unwind`: usable in worker bodies).
pub fn nleaf_eval(l: &NLeaf, j: usize, Ghost(n): Ghost<nat>) -> (r: Truth)
    requires nleaf_wf(*l, n), j < n,
    ensures r == nlv(*l, j as int),
    no_unwind
{
    proof {
        reveal(nleaf_wf);
        reveal(nlv);
    }
    match l {
        NLeaf::DkR { codes, lo, hi, neg, nc, nt } => {
            let x = codes_get(codes, j);
            let r = if x == *nc { *nt } else { tr((*lo <= x && x < *hi) != *neg) };
            proof {
                assert(r == dkr_truth(codes_at(*codes, j as int), *lo, *hi, *neg, *nc, *nt));
                assert(nlv(*l, j as int) == dkr_truth(codes_at(*codes, j as int), *lo, *hi, *neg, *nc, *nt));
                assert(r == nlv(*l, j as int));
            }
            r
        },
        NLeaf::DkTab { codes, tab } => {
            let x = codes_get(codes, j);
            let _tl = tab.len();
            proof {
                assert(0 <= codes_at(*codes, j as int) < tab@.len());
            }
            let r = tab[x as usize];
            proof {
                assert(nlv(*l, j as int) == tab@[codes_at(*codes, j as int)]);
                assert(r == nlv(*l, j as int));
            }
            r
        },
        NLeaf::NulK { op, col, valid, c, half } => {
            let r = if valid[j] == 0 {
                Truth::Unknown
            } else {
                let x = icol_get(col, j);
                tr(holds(*op, ord_exec(x, *c, *half)))
            };
            proof {
                assert(nlv(*l, j as int) == (if valid@[j as int] == 0 { Truth::Unknown }
                    else { truth_of(cmp_holds(*op, ord_half(ncol_val(*col, j as int), *c as int, *half))) }));
                assert(r == nlv(*l, j as int));
            }
            r
        },
        NLeaf::NulIs { valid, neg } => {
            let r = tr((valid[j] == 0) != *neg);
            proof {
                assert(nlv(*l, j as int) == truth_of((valid@[j as int] == 0) != *neg));
                assert(r == nlv(*l, j as int));
            }
            r
        },
    }
}

/// The leaf of `NOT` of the leaf (Kleene: `Unknown` stays `Unknown`).
pub fn nleaf_neg(l: &NLeaf, Ghost(n): Ghost<nat>) -> (r: NLeaf)
    requires nleaf_wf(*l, n),
    ensures nleaf_wf(r, n), forall|j: int| 0 <= j < n ==> #[trigger] nlv(r, j) == truth_not(nlv(*l, j)),
{
    proof {
        reveal(nleaf_wf);
        reveal(nlv);
    }
    match l {
        NLeaf::DkR { codes, lo, hi, neg, nc, nt } =>
            NLeaf::DkR { codes: codes_copy(codes), lo: *lo, hi: *hi, neg: !*neg, nc: *nc, nt: t_not(*nt) },
        NLeaf::DkTab { codes, tab } => {
            let m = tab.len();
            let mut t2: Vec<Truth> = Vec::with_capacity(m);
            let mut e: usize = 0;
            while e < m
                invariant
                    m == tab@.len(),
                    e <= m,
                    t2@.len() == e,
                    forall|q: int| 0 <= q < e ==> #[trigger] t2@[q] == truth_not(tab@[q]),
                decreases m - e,
            {
                t2.push(t_not(tab[e]));
                e = e + 1;
            }
            NLeaf::DkTab { codes: codes_copy(codes), tab: t2 }
        },
        NLeaf::NulK { op, col, valid, c, half } => {
            let nop = match op {
                CmpOp::Eq => CmpOp::Ne,
                CmpOp::Ne => CmpOp::Eq,
                CmpOp::Lt => CmpOp::Ge,
                CmpOp::Le => CmpOp::Gt,
                CmpOp::Gt => CmpOp::Le,
                CmpOp::Ge => CmpOp::Lt,
            };
            NLeaf::NulK { op: nop, col: ncol_copy(col), valid: *valid, c: *c, half: *half }
        },
        NLeaf::NulIs { valid, neg } => NLeaf::NulIs { valid: *valid, neg: !*neg },
    }
}

/// The leaf is evaluated by window compares (no per-row evaluation in `nleaf_mask`).
pub fn nleaf_cheap(l: &NLeaf) -> (r: bool)
    no_unwind
{
    match l {
        NLeaf::DkR { codes: Codes::U64(_), .. } => false,
        NLeaf::DkR { .. } => true,
        NLeaf::DkTab { codes: Codes::U64(_), .. } => false,
        NLeaf::DkTab { .. } => true,
        NLeaf::NulK { col: NCol::I32(_), .. } => true,
        NLeaf::NulK { .. } => false,
        NLeaf::NulIs { .. } => true,
    }
}

// ------------------------------------------------------------------------------------------- 64-row windows

/// A `DkR` row with code `x` is `True` (`ntt`: the leaf's truth on the NULL code is `True`).
pub open spec fn dkr_hit(x: int, lo: u64, hi: u64, neg: bool, nc: u64, ntt: bool) -> bool {
    if x == nc as int { ntt } else { (lo as int <= x && x < hi as int) != neg }
}

fn dkr_mask_8(v: &'static [u8], lo: u64, hi: u64, neg: bool, nc: u64, ntt: bool, s: usize) -> (m: u64)
    requires s + 64 <= v@.len(), s + 64 <= usize::MAX, lo <= hi,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == dkr_hit(v@[s + q] as int, lo, hi, neg, nc, ntt),
    no_unwind
{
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
            lo <= hi,
            j <= 64,
            forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && dkr_hit(piece@[q] as int, lo, hi, neg, nc, ntt)),
        decreases 64 - j,
    {
        let x = piece[j] as u64;
        let inr = (lo <= x) == (x < hi);
        let p = if x == nc { ntt } else { inr != neg };
        proof {
            assert(p == dkr_hit(piece@[j as int] as int, lo, hi, neg, nc, ntt));
        }
        let ghost m0 = m;
        m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q)
                == (q < j + 1 && dkr_hit(piece@[q] as int, lo, hi, neg, nc, ntt)) by {
                lemma_set(m0, j as u64, p, q as u64);
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == dkr_hit(v@[s + q] as int, lo, hi, neg, nc, ntt) by {
            assert(piece@[q] == v@[s + q]);
        }
    }
    m
}

fn tab_mask_8(v: &'static [u8], tab: &Vec<Truth>, s: usize) -> (m: u64)
    requires s + 64 <= v@.len(), s + 64 <= usize::MAX, forall|q: int| 0 <= q < 64 ==> (#[trigger] v@[s + q] as int) < tab@.len(),
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (tab@[v@[s + q] as int] == Truth::True),
    no_unwind
{
    let (h, _) = v.split_at(s + 64);
    let (_, piece) = h.split_at(s);
    let mut m: u64 = 0;
    let mut j: usize = 0;
    proof {
        assert forall|q: int| 0 <= q < 64 implies !#[trigger] mbit(m, q) by {
            lemma_mbit_zero(q as u64);
        }
        assert forall|q: int| 0 <= q < 64 implies (#[trigger] piece@[q] as int) < tab@.len() by {
            assert(piece@[q] == v@[s + q]);
        }
    }
    while j < 64
        invariant
            piece@ == v@.subrange(s as int, s + 64),
            s + 64 <= v@.len(),
            forall|q: int| 0 <= q < 64 ==> (#[trigger] piece@[q] as int) < tab@.len(),
            j <= 64,
            forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && tab@[piece@[q] as int] == Truth::True),
        decreases 64 - j,
    {
        let t = tab[piece[j] as usize];
        let p = match t {
            Truth::True => true,
            _ => false,
        };
        let ghost m0 = m;
        m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < j + 1 && tab@[piece@[q] as int] == Truth::True) by {
                lemma_set(m0, j as u64, p, q as u64);
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (tab@[v@[s + q] as int] == Truth::True) by {
            assert(piece@[q] == v@[s + q]);
        }
    }
    m
}

fn dkr_mask_16(v: &'static [u16], lo: u64, hi: u64, neg: bool, nc: u64, ntt: bool, s: usize) -> (m: u64)
    requires s + 64 <= v@.len(), s + 64 <= usize::MAX, lo <= hi,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == dkr_hit(v@[s + q] as int, lo, hi, neg, nc, ntt),
    no_unwind
{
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
            lo <= hi,
            j <= 64,
            forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && dkr_hit(piece@[q] as int, lo, hi, neg, nc, ntt)),
        decreases 64 - j,
    {
        let x = piece[j] as u64;
        let inr = (lo <= x) == (x < hi);
        let p = if x == nc { ntt } else { inr != neg };
        proof {
            assert(p == dkr_hit(piece@[j as int] as int, lo, hi, neg, nc, ntt));
        }
        let ghost m0 = m;
        m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q)
                == (q < j + 1 && dkr_hit(piece@[q] as int, lo, hi, neg, nc, ntt)) by {
                lemma_set(m0, j as u64, p, q as u64);
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == dkr_hit(v@[s + q] as int, lo, hi, neg, nc, ntt) by {
            assert(piece@[q] == v@[s + q]);
        }
    }
    m
}

fn tab_mask_16(v: &'static [u16], tab: &Vec<Truth>, s: usize) -> (m: u64)
    requires s + 64 <= v@.len(), s + 64 <= usize::MAX, forall|q: int| 0 <= q < 64 ==> (#[trigger] v@[s + q] as int) < tab@.len(),
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (tab@[v@[s + q] as int] == Truth::True),
    no_unwind
{
    let (h, _) = v.split_at(s + 64);
    let (_, piece) = h.split_at(s);
    let mut m: u64 = 0;
    let mut j: usize = 0;
    proof {
        assert forall|q: int| 0 <= q < 64 implies !#[trigger] mbit(m, q) by {
            lemma_mbit_zero(q as u64);
        }
        assert forall|q: int| 0 <= q < 64 implies (#[trigger] piece@[q] as int) < tab@.len() by {
            assert(piece@[q] == v@[s + q]);
        }
    }
    while j < 64
        invariant
            piece@ == v@.subrange(s as int, s + 64),
            s + 64 <= v@.len(),
            forall|q: int| 0 <= q < 64 ==> (#[trigger] piece@[q] as int) < tab@.len(),
            j <= 64,
            forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && tab@[piece@[q] as int] == Truth::True),
        decreases 64 - j,
    {
        let t = tab[piece[j] as usize];
        let p = match t {
            Truth::True => true,
            _ => false,
        };
        let ghost m0 = m;
        m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < j + 1 && tab@[piece@[q] as int] == Truth::True) by {
                lemma_set(m0, j as u64, p, q as u64);
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (tab@[v@[s + q] as int] == Truth::True) by {
            assert(piece@[q] == v@[s + q]);
        }
    }
    m
}

fn dkr_mask_32(v: &'static [u32], lo: u64, hi: u64, neg: bool, nc: u64, ntt: bool, s: usize) -> (m: u64)
    requires s + 64 <= v@.len(), s + 64 <= usize::MAX, lo <= hi,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == dkr_hit(v@[s + q] as int, lo, hi, neg, nc, ntt),
    no_unwind
{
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
            lo <= hi,
            j <= 64,
            forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && dkr_hit(piece@[q] as int, lo, hi, neg, nc, ntt)),
        decreases 64 - j,
    {
        let x = piece[j] as u64;
        let inr = (lo <= x) == (x < hi);
        let p = if x == nc { ntt } else { inr != neg };
        proof {
            assert(p == dkr_hit(piece@[j as int] as int, lo, hi, neg, nc, ntt));
        }
        let ghost m0 = m;
        m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q)
                == (q < j + 1 && dkr_hit(piece@[q] as int, lo, hi, neg, nc, ntt)) by {
                lemma_set(m0, j as u64, p, q as u64);
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == dkr_hit(v@[s + q] as int, lo, hi, neg, nc, ntt) by {
            assert(piece@[q] == v@[s + q]);
        }
    }
    m
}

fn tab_mask_32(v: &'static [u32], tab: &Vec<Truth>, s: usize) -> (m: u64)
    requires s + 64 <= v@.len(), s + 64 <= usize::MAX, forall|q: int| 0 <= q < 64 ==> (#[trigger] v@[s + q] as int) < tab@.len(),
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (tab@[v@[s + q] as int] == Truth::True),
    no_unwind
{
    let (h, _) = v.split_at(s + 64);
    let (_, piece) = h.split_at(s);
    let mut m: u64 = 0;
    let mut j: usize = 0;
    proof {
        assert forall|q: int| 0 <= q < 64 implies !#[trigger] mbit(m, q) by {
            lemma_mbit_zero(q as u64);
        }
        assert forall|q: int| 0 <= q < 64 implies (#[trigger] piece@[q] as int) < tab@.len() by {
            assert(piece@[q] == v@[s + q]);
        }
    }
    while j < 64
        invariant
            piece@ == v@.subrange(s as int, s + 64),
            s + 64 <= v@.len(),
            forall|q: int| 0 <= q < 64 ==> (#[trigger] piece@[q] as int) < tab@.len(),
            j <= 64,
            forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && tab@[piece@[q] as int] == Truth::True),
        decreases 64 - j,
    {
        let t = tab[piece[j] as usize];
        let p = match t {
            Truth::True => true,
            _ => false,
        };
        let ghost m0 = m;
        m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < j + 1 && tab@[piece@[q] as int] == Truth::True) by {
                lemma_set(m0, j as u64, p, q as u64);
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (tab@[v@[s + q] as int] == Truth::True) by {
            assert(piece@[q] == v@[s + q]);
        }
    }
    m
}

fn valid_mask(v: &'static [u8], s: usize) -> (m: u64)
    requires s + 64 <= v@.len(), s + 64 <= usize::MAX,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (v@[s + q] != 0),
    no_unwind
{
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
            forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && piece@[q] != 0),
        decreases 64 - j,
    {
        let p = piece[j] != 0;
        let ghost m0 = m;
        m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < j + 1 && piece@[q] != 0) by {
                lemma_set(m0, j as u64, p, q as u64);
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (v@[s + q] != 0) by {
            assert(piece@[q] == v@[s + q]);
        }
    }
    m
}

/// (64 rows from `s`) Bit `q`: the leaf is `True` on row `s + q`, one row at a time.
fn rows_nmask(l: &NLeaf, n: usize, s: usize) -> (m: u64)
    requires nleaf_wf(*l, n as nat), s + 64 <= n,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (nlv(*l, s + q) == Truth::True),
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
            nleaf_wf(*l, n as nat), s + 64 <= n,
            j <= 64,
            forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && nlv(*l, s + q) == Truth::True),
        decreases 64 - j,
    {
        let p = match nleaf_eval(l, s + j, Ghost(n as nat)) {
            Truth::True => true,
            _ => false,
        };
        let ghost m0 = m;
        m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < j + 1 && nlv(*l, s + q) == Truth::True) by {
                lemma_set(m0, j as u64, p, q as u64);
            }
        }
        j = j + 1;
    }
    m
}

#[verifier::spinoff_prover]
fn dkr_nmask(l: &NLeaf, n: usize, s: usize) -> (m: u64)
    requires nleaf_wf(*l, n as nat), s + 64 <= n, *l is DkR,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (nlv(*l, s + q) == Truth::True),
    no_unwind
{
    proof {
        reveal(nleaf_wf);
        reveal(nlv);
    }
    match l {
        NLeaf::DkR { codes, lo, hi, neg, nc, nt } => {
            let ntt = match nt {
                Truth::True => true,
                _ => false,
            };
            let w = match codes {
                Codes::U8(v) => dkr_mask_8(*v, *lo, *hi, *neg, *nc, ntt, s),
                Codes::U16(v) => dkr_mask_16(*v, *lo, *hi, *neg, *nc, ntt, s),
                Codes::U32(v) => dkr_mask_32(*v, *lo, *hi, *neg, *nc, ntt, s),
                Codes::U64(_) => {
                    return rows_nmask(l, n, s);
                },
            };
            proof {
                assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(w, q) == (nlv(*l, s + q) == Truth::True) by {
                    assert(mbit(w, q) == dkr_hit(codes_at(*codes, s + q), *lo, *hi, *neg, *nc, ntt));
                }
            }
            w
        },
        _ => rows_nmask(l, n, s),
    }
}

#[verifier::spinoff_prover]
fn tab_nmask(l: &NLeaf, n: usize, s: usize) -> (m: u64)
    requires nleaf_wf(*l, n as nat), s + 64 <= n, *l is DkTab,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (nlv(*l, s + q) == Truth::True),
    no_unwind
{
    proof {
        reveal(nleaf_wf);
        reveal(nlv);
    }
    match l {
        NLeaf::DkTab { codes, tab } => {
            proof {
                assert forall|q: int| 0 <= q < 64 implies 0 <= #[trigger] codes_at(*codes, s + q) < tab@.len() by {
                    assert(0 <= s + q < n);
                }
            }
            let w = match codes {
                Codes::U8(v) => {
                    proof {
                        assert forall|q: int| 0 <= q < 64 implies (#[trigger] v@[s + q] as int) < tab@.len() by {
                            assert(codes_at(*codes, s + q) == v@[s + q] as int);
                        }
                    }
                    tab_mask_8(*v, tab, s)
                },
                Codes::U16(v) => {
                    proof {
                        assert forall|q: int| 0 <= q < 64 implies (#[trigger] v@[s + q] as int) < tab@.len() by {
                            assert(codes_at(*codes, s + q) == v@[s + q] as int);
                        }
                    }
                    tab_mask_16(*v, tab, s)
                },
                Codes::U32(v) => {
                    proof {
                        assert forall|q: int| 0 <= q < 64 implies (#[trigger] v@[s + q] as int) < tab@.len() by {
                            assert(codes_at(*codes, s + q) == v@[s + q] as int);
                        }
                    }
                    tab_mask_32(*v, tab, s)
                },
                Codes::U64(_) => {
                    return rows_nmask(l, n, s);
                },
            };
            proof {
                assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(w, q) == (nlv(*l, s + q) == Truth::True) by {
                    assert(mbit(w, q) == (tab@[codes_at(*codes, s + q)] == Truth::True));
                }
            }
            w
        },
        _ => rows_nmask(l, n, s),
    }
}

#[verifier::spinoff_prover]
fn nul_nmask(l: &NLeaf, n: usize, s: usize) -> (m: u64)
    requires nleaf_wf(*l, n as nat), s + 64 <= n, *l is NulK || *l is NulIs,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (nlv(*l, s + q) == Truth::True),
    no_unwind
{
    proof {
        reveal(nleaf_wf);
        reveal(nlv);
    }
    match l {
        NLeaf::NulK { op, col: NCol::I32(v), valid, c, half } => {
            let w = intk_mask32(*op, *v, *c, *half, s);
            let vm = valid_mask(*valid, s);
            let m = w & vm;
            proof {
                assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (nlv(*l, s + q) == Truth::True) by {
                    lemma_mbit_and(w, vm, q as u64);
                }
            }
            m
        },
        NLeaf::NulIs { valid, neg } => {
            let vm = valid_mask(*valid, s);
            let m = if *neg { vm } else { vm ^ 0xffff_ffff_ffff_ffffu64 };
            proof {
                assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (nlv(*l, s + q) == Truth::True) by {
                    let c = q as u64;
                    if !*neg {
                        assert(((0xffff_ffff_ffff_ffffu64 >> c) & 1u64 == 1u64)) by (bit_vector) requires c < 64;
                        lemma_mbit_xor(vm, 0xffff_ffff_ffff_ffffu64, c);
                    }
                }
            }
            m
        },
        _ => rows_nmask(l, n, s),
    }
}

pub fn nleaf_mask(l: &NLeaf, n: usize, s: usize, care: u64) -> (m: u64)
    requires nleaf_wf(*l, n as nat), s + 64 <= n,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (mbit(care, q) && nlv(*l, s + q) == Truth::True),
    no_unwind
{
    let w = match l {
        NLeaf::DkR { .. } => dkr_nmask(l, n, s),
        NLeaf::DkTab { .. } => tab_nmask(l, n, s),
        _ => nul_nmask(l, n, s),
    };
    let m = w & care;
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (mbit(care, q) && nlv(*l, s + q) == Truth::True) by {
            lemma_mbit_and(w, care, q as u64);
        }
    }
    m
}

} // verus!
