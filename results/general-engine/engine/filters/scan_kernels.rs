//! Fast filter scans of one base input of a FROM block: a single-input condition of a supported form (column vs
//! constant or column vs column comparisons, LIKE with a constant pattern, AND / OR / NOT of these) is compiled once
//! into a `Kern` over the stored column slices (constants evaluated and aligned once), then evaluated per row
//! without walking the AST or building values. Large scans run as contiguous chunks on `fork_join` workers (LIKE
//! included: the matcher `literal_like_matcher::like_range` is `no_unwind`; a row outside its ASCII fast path fails the scan).
//! Text leaves read every flat text layout (`TxtCol`); a condition on a dictionary-coded column (comparison or LIKE)
//! is evaluated once per dictionary entry into a truth table indexed by the row's code.
//!
//! Meaning: `kv(kern, j)` is the truth on row `j`; `compile` proves it equal to `eval_pred` on the environment row of
//! the single tuple of row `j` (`pred_at`). A scan's output is `filt(kern, src)`: the ids of `src` (in order) whose
//! truth is `True`; chunk outputs concatenate to the output of the whole source (`lemma_filt_add`).
//! `kernel_filter_all` combines the kernels of several conjuncts into one conjunction (the non-LIKE ones first) so a
//! base input is scanned once for all of them; `kernel_filter_pre` also takes kernels the caller built itself, e.g.
//! `bits_kern`: the membership of an integer column's value in a dense set (`Leaf::Bits`, the plan of an IN subquery).
//! A comparison of `SUBSTRING(text column FROM constant [FOR constant])` with a text constant is a text leaf over the
//! substring of the row's bytes (`Leaf::SubK`; ASCII rows only, like LIKE: another row fails the scan).
//! Scans first run the integer ranges of the kernel's conjunction spine (`RPlan`: closed `[lo, hi]` ranges from the
//! constant comparisons, or their complements for `<>`) block by block, one tight pass per range over the survivors;
//! the whole kernel is then evaluated only on the rows passing every range, and not at all when the ranges are the
//! whole kernel.
use vstd::prelude::*;
use std::sync::Arc;
use vstd::slice::slice_subrange;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::numeric::*;
use crate::spec::datetime::*;
use crate::spec::text::lex_cmp;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::fns::like::like_value;
use crate::exec::ast::*;
use crate::exec::numeric::pow10_exec;
use crate::flat_tables::{ColumnSlice, slice_value, slice_wf, slice_len, TABLE_COUNT};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use crate::agent::values::sql_values::*;
use crate::agent::expressions::text::like_and_substring::{
    LikePattern, like_pattern_wf, like_truth, like_compile, lemma_sub_ascii, lemma_sub_eval, oend, pos_ok, sub_bounds,
    sub_end, sub_text
};
use crate::agent::expressions::text::prefix_like::{pfx_ok, prefix_len, like_prefix};
use crate::spec::chars::{chars, concat};
use crate::spec::fns::substring::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::relations::conjunct_reads::lemma_env_col;
use crate::agent::expressions::row_evaluation::ev_expr;
use crate::agent::planning::column_references::{expr_avoids, skip_range};
use crate::engine_link::locality::*;
use crate::agent::filters::nullable_kernel_leaves::{NLeaf, nlv, nleaf_wf, nleaf_eval, nleaf_neg};
use crate::agent::expressions::compiled_expressions::{truth_res, lemma_like_eval_row, bytes_vec, lemma_tcol_len};
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_cbnd};
use crate::agent::support::zeroed_buffers::zeros_u64;
use crate::agent::support::bit_words::{bit, lemma_bit_set, lemma_bit_zero, lemma_word_bit};
use crate::agent::relations::tuple_lists::{single_tuple, null_tuple};
use crate::agent::expressions::text::literal_like_matcher::like_range;
use crate::agent::planning::subquery_conjunct_plans::{
    IntSet, set_has, key_val, build_set, vals_has
};
use crate::agent::storage_access::typed_column_reads::{NCol, ncol_len, ncol_val, ncol_copy};

verus! {

// ------------------------------------------------------------------------------------------- compiled conditions

/// One comparison of a row, precompiled.
pub enum Leaf {
    /// `ord_half(x, c, half)` of the column's integer `x` satisfies `op`.
    IntK { op: CmpOp, col: NCol, c: i128, half: bool },
    /// `sign(x - y)` of two integer columns satisfies `op`.
    IntCC { op: CmpOp, x: NCol, y: NCol },
    /// The text column compares to the bytes `lit` by `op`.
    TextK { op: CmpOp, txt: TxtCol, lit: Vec<u8> },
    /// LIKE of the text column against a checked pattern (`None` on a row outside the ASCII fast path); `pre > 0`:
    /// the pattern is `pre` plain bytes and one final `%` (`prefix_like::pfx_ok`), matched by a prefix comparison.
    Like { txt: TxtCol, lp: LikePattern, pre: usize },
    /// `SUBSTRING` of the text column (1-based character `start`, exclusive character `end` or to the end) compares
    /// to the bytes `lit` by `op` (`None` on a row that is not ASCII).
    SubK { op: CmpOp, txt: TxtCol, start: i128, end: Option<i128>, lit: Vec<u8> },
    /// The same `SUBSTRING` of the text column equals one of the byte strings `lits` (an OR of `SubK` equalities on
    /// one column and one substring, e.g. an IN list; `None` on a row that is not ASCII). `tab` (when not empty) is
    /// the bitmap of the literals' 2-byte codes (`tab_ok`: every literal has 2 bytes).
    SubIn { txt: TxtCol, start: i128, end: Option<i128>, lits: Vec<Vec<u8>>, tab: Vec<u64> },
    /// The same truth on every row.
    Const(Truth),
    /// A truth per dictionary code: row `j`'s truth is `tab[codes[j]]` (a condition on a dictionary-coded column).
    Codes { codes: &'static [u8], tab: Vec<Truth> },
    /// The membership of the column's integer `x` in the dense set `lo + i` for `bits[i]` (negated when `neg`).
    Bits { col: NCol, lo: i64, bits: Arc<Vec<bool>>, neg: bool },
    /// A leaf over a column that holds NULLs (a sorted-dictionary or a nullable column, `nullable_kernel_leaves`).
    Nk(NLeaf),
}

pub open spec fn bits_has(lo: int, bits: Seq<bool>, x: int) -> bool {
    lo <= x < lo + bits.len() && bits[x - lo]
}

/// A precompiled condition: comparisons under Kleene AND / OR / NOT.
pub enum Kern {
    Leaf(Leaf),
    And(Box<Kern>, Box<Kern>),
    Or(Box<Kern>, Box<Kern>),
    Not(Box<Kern>),
}

/// The order of `x` against `c` (`half`: against `c + 1/2`, never equal).
pub open spec fn ord_half(x: int, c: int, half: bool) -> int {
    if half {
        if x <= c { -1 } else { 1 }
    } else {
        sign(x - c)
    }
}

pub open spec fn tslice_wf(o: &'static [i64], b: &'static [u8], n: nat) -> bool {
    slice_wf(ColumnSlice::Text(o, b)) && o@.len() == n + 1 && b@.len() <= usize::MAX
}

pub open spec fn text_row(o: &'static [i64], b: &'static [u8], j: int) -> Seq<u8> {
    b@.subrange(o@[j] - o@[0], o@[j + 1] - o@[0])
}

/// A flat text column in any of the stored layouts.
pub enum TxtCol {
    /// Row `j` is `b[o[j] - o[0] .. o[j + 1] - o[0]]` (the flat slice layout).
    Rel64(&'static [i64], &'static [u8]),
    /// Row `j` is `b[o[j] .. o[j + 1]]` (32-bit offsets).
    Abs32(&'static [u32], &'static [u8]),
    /// Row `j` is `b[o[j] .. o[j + 1]]` (64-bit offsets from 0).
    Abs64(&'static [i64], &'static [u8]),
}

pub open spec fn txt_bytes(t: TxtCol) -> Seq<u8> {
    match t {
        TxtCol::Rel64(_, b) => b@,
        TxtCol::Abs32(_, b) => b@,
        TxtCol::Abs64(_, b) => b@,
    }
}

pub open spec fn txt_wf(t: TxtCol, n: nat) -> bool {
    match t {
        TxtCol::Rel64(o, b) => tslice_wf(o, b, n),
        TxtCol::Abs32(o, b) => o@.len() == n + 1 && b@.len() <= usize::MAX
            && forall|i: int| #![trigger o@[i]] 0 <= i < n ==> o@[i] <= o@[i + 1] && o@[i + 1] <= b@.len(),
        TxtCol::Abs64(o, b) => o@.len() == n + 1 && b@.len() <= usize::MAX
            && forall|i: int| 0 <= i < n ==> 0 <= #[trigger] o@[i] <= o@[i + 1] <= b@.len(),
    }
}

pub open spec fn txt_row(t: TxtCol, j: int) -> Seq<u8> {
    match t {
        TxtCol::Rel64(o, b) => text_row(o, b, j),
        TxtCol::Abs32(o, b) => b@.subrange(o@[j] as int, o@[j + 1] as int),
        TxtCol::Abs64(o, b) => b@.subrange(o@[j] as int, o@[j + 1] as int),
    }
}

/// `x` equals one of `lits[lo .. hi]` (opaque: keeps the quantifier out of every unfolding of `lv`).
#[verifier::opaque]
pub open spec fn in_rng(x: Seq<u8>, lits: Seq<Vec<u8>>, lo: int, hi: int) -> bool {
    exists|q: int| lo <= q < hi && (#[trigger] lits[q])@ == x
}

/// The truth of a `SubIn` leaf on row `j` (opaque: keeps `lv` small).
#[verifier::opaque]
pub open spec fn sub_in_lv(txt: TxtCol, start: i128, end: Option<i128>, lits: Seq<Vec<u8>>, j: int) -> Truth {
    truth_of(in_rng(sub_text(txt_row(txt, j), start, end), lits, 0, lits.len() as int))
}

pub open spec fn leaf_wf(l: Leaf, n: nat) -> bool {
    match l {
        Leaf::IntK { op, col, c, half } => ncol_len(col) == n,
        Leaf::IntCC { op, x, y } => ncol_len(x) == n && ncol_len(y) == n,
        Leaf::TextK { op, txt, lit } => txt_wf(txt, n),
        Leaf::Like { txt, lp, pre } => txt_wf(txt, n) && like_pattern_wf(lp) && (pre > 0 ==> pfx_ok(lp.pat@, lp.esc, pre as int)),
        Leaf::SubK { op, txt, start, end, lit } => txt_wf(txt, n) && pos_ok(start) && (end matches Some(x) ==> pos_ok(x)),
        Leaf::SubIn { txt, start, end, lits, tab } => txt_wf(txt, n) && pos_ok(start) && (end matches Some(x) ==> pos_ok(x))
            && (tab@.len() != 0 ==> tab_ok(tab@, lits@)),
        Leaf::Const(_) => true,
        Leaf::Codes { codes, tab } => codes@.len() == n && forall|j: int| 0 <= j < n ==> (#[trigger] codes@[j] as int) < tab@.len(),
        Leaf::Bits { col, lo, bits, neg } => ncol_len(col) == n,
        Leaf::Nk(x) => nleaf_wf(x, n),
    }
}

pub open spec fn lv(l: Leaf, j: int) -> Truth {
    match l {
        Leaf::IntK { op, col, c, half } => truth_of(cmp_holds(op, ord_half(ncol_val(col, j), c as int, half))),
        Leaf::IntCC { op, x, y } => truth_of(cmp_holds(op, sign(ncol_val(x, j) - ncol_val(y, j)))),
        Leaf::TextK { op, txt, lit } => truth_of(cmp_holds(op, lex_cmp(txt_row(txt, j), lit@))),
        Leaf::Like { txt, lp, .. } => truth_of(like_truth(lp, txt_row(txt, j))),
        Leaf::SubK { op, txt, start, end, lit } => truth_of(cmp_holds(op, lex_cmp(sub_text(txt_row(txt, j), start, end), lit@))),
        Leaf::SubIn { txt, start, end, lits, .. } => sub_in_lv(txt, start, end, lits@, j),
        Leaf::Const(t) => t,
        Leaf::Codes { codes, tab } => tab@[codes@[j] as int],
        Leaf::Bits { col, lo, bits, neg } => truth_of(bits_has(lo as int, (*bits)@, ncol_val(col, j)) != neg),
        Leaf::Nk(x) => nlv(x, j),
    }
}

pub open spec fn kern_wf(k: Kern, n: nat) -> bool
    decreases k,
{
    match k {
        Kern::Leaf(l) => leaf_wf(l, n),
        Kern::And(a, b) => kern_wf(*a, n) && kern_wf(*b, n),
        Kern::Or(a, b) => kern_wf(*a, n) && kern_wf(*b, n),
        Kern::Not(a) => kern_wf(*a, n),
    }
}

/// The kernel has a LIKE or SUBSTRING leaf (its rows may fall outside the ASCII fast path, so its scans can fail).
pub open spec fn has_like(k: Kern) -> bool
    decreases k,
{
    match k {
        Kern::Leaf(l) => l is Like || l is SubK || l is SubIn,
        Kern::And(a, b) => has_like(*a) || has_like(*b),
        Kern::Or(a, b) => has_like(*a) || has_like(*b),
        Kern::Not(a) => has_like(*a),
    }
}

pub open spec fn kv(k: Kern, j: int) -> Truth
    decreases k,
{
    match k {
        Kern::Leaf(l) => lv(l, j),
        Kern::And(a, b) => truth_and(kv(*a, j), kv(*b, j)),
        Kern::Or(a, b) => truth_or(kv(*a, j), kv(*b, j)),
        Kern::Not(a) => truth_not(kv(*a, j)),
    }
}

pub open spec fn pred_at<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, p: Pred, id: u32) -> Result<Truth, SqlError> {
    eval_pred(db, env_row(db, env, single_tuple(env.inputs@.len() as nat, k, id)), p)
}

// ------------------------------------------------------------------------------------------- per-row evaluation

pub fn holds(op: CmpOp, o: i8) -> (r: bool)
    ensures r == cmp_holds(op, o as int),
    no_unwind
{
    match op {
        CmpOp::Eq => o == 0,
        CmpOp::Ne => o != 0,
        CmpOp::Lt => o < 0,
        CmpOp::Le => o <= 0,
        CmpOp::Gt => o > 0,
        CmpOp::Ge => o >= 0,
    }
}

pub fn tr(b: bool) -> (r: Truth)
    ensures r == truth_of(b),
    no_unwind
{
    if b { Truth::True } else { Truth::False }
}

fn t_and(a: Truth, b: Truth) -> (r: Truth)
    ensures r == truth_and(a, b),
    no_unwind
{
    match a {
        Truth::False => Truth::False,
        Truth::True => b,
        Truth::Unknown => match b {
            Truth::False => Truth::False,
            _ => Truth::Unknown,
        },
    }
}

fn t_or(a: Truth, b: Truth) -> (r: Truth)
    ensures r == truth_or(a, b),
    no_unwind
{
    match a {
        Truth::True => Truth::True,
        Truth::False => b,
        Truth::Unknown => match b {
            Truth::True => Truth::True,
            _ => Truth::Unknown,
        },
    }
}

pub fn t_not(a: Truth) -> (r: Truth)
    ensures r == truth_not(a),
    no_unwind
{
    match a {
        Truth::True => Truth::False,
        Truth::False => Truth::True,
        Truth::Unknown => Truth::Unknown,
    }
}

pub fn ord_exec(x: i128, c: i128, half: bool) -> (r: i8)
    ensures r as int == ord_half(x as int, c as int, half),
    no_unwind
{
    if half {
        if x <= c { -1 } else { 1 }
    } else if x < c {
        -1
    } else if x == c {
        0
    } else {
        1
    }
}

pub fn icol_get(c: &NCol, j: usize) -> (r: i128)
    requires j < ncol_len(*c),
    ensures r as int == ncol_val(*c, j as int),
    no_unwind
{
    match c {
        NCol::I32(v) => v[j] as i128,
        NCol::I64(v) => v[j] as i128,
        NCol::N(v) => v[j],
    }
}

fn row_bounds(o: &'static [i64], b: &'static [u8], j: usize, Ghost(n): Ghost<nat>) -> (r: (usize, usize))
    requires tslice_wf(o, b, n), j < n,
    ensures
        r.0 <= r.1 <= b@.len(),
        r.0 as int == o@[j as int] - o@[0],
        r.1 as int == o@[j + 1] - o@[0],
        text_row(o, b, j as int) == b@.subrange(r.0 as int, r.1 as int),
    no_unwind
{
    proof {
        assert(0 <= o@[0]);
        assert(o@[0] <= o@[j as int]);
        assert(o@[j as int] <= o@[j + 1]);
        assert(o@[j + 1] <= o@[o@.len() - 1]);
    }
    let base = o[0];
    let lo = (o[j] - base) as usize;
    let hi = (o[j + 1] - base) as usize;
    (lo, hi)
}

pub fn txt_bytes_exec(t: &TxtCol) -> (r: &'static [u8])
    ensures r@ == txt_bytes(*t),
    no_unwind
{
    match t {
        TxtCol::Rel64(_, b) => *b,
        TxtCol::Abs32(_, b) => *b,
        TxtCol::Abs64(_, b) => *b,
    }
}

fn txt_bounds(t: &TxtCol, j: usize, Ghost(n): Ghost<nat>) -> (r: (usize, usize))
    requires txt_wf(*t, n), j < n,
    ensures
        r.0 <= r.1 <= txt_bytes(*t).len(),
        txt_row(*t, j as int) == txt_bytes(*t).subrange(r.0 as int, r.1 as int),
    no_unwind
{
    match t {
        TxtCol::Rel64(o, b) => row_bounds(o, b, j, Ghost(n)),
        TxtCol::Abs32(o, b) => {
            proof {
                assert(o@[j as int] <= o@[j + 1]);
                assert(o@[j + 1] <= b@.len());
            }
            (o[j] as usize, o[j + 1] as usize)
        },
        TxtCol::Abs64(o, b) => {
            proof {
                assert(0 <= o@[j as int] <= o@[j + 1] <= b@.len());
            }
            (o[j] as usize, o[j + 1] as usize)
        },
    }
}

fn range_cmp(b: &[u8], lo: usize, hi: usize, c: &Vec<u8>) -> (r: i8)
    requires lo <= hi <= b@.len(),
    ensures r as int == lex_cmp(b@.subrange(lo as int, hi as int), c@),
    no_unwind
{
    let ghost a = b@.subrange(lo as int, hi as int);
    let na = hi - lo;
    let nc = c.len();
    let mut i: usize = 0;
    proof {
        assert(a.subrange(0, na as int) =~= a);
        assert(c@.subrange(0, nc as int) =~= c@);
    }
    while i < na && i < nc
        invariant
            lo <= hi <= b@.len(),
            na == hi - lo,
            a == b@.subrange(lo as int, hi as int),
            a.len() == na,
            nc == c@.len(),
            i <= na,
            i <= nc,
            lex_cmp(a.subrange(i as int, na as int), c@.subrange(i as int, nc as int)) == lex_cmp(a, c@),
        decreases na - i,
    {
        let x = b[lo + i];
        let y = c[i];
        let ghost sa = a.subrange(i as int, na as int);
        let ghost sc = c@.subrange(i as int, nc as int);
        assert(sa[0] == x && sc[0] == y);
        if x < y {
            return -1;
        }
        if x > y {
            return 1;
        }
        assert(sa.drop_first() =~= a.subrange(i + 1, na as int));
        assert(sc.drop_first() =~= c@.subrange(i + 1, nc as int));
        i = i + 1;
    }
    let ghost sa = a.subrange(i as int, na as int);
    let ghost sc = c@.subrange(i as int, nc as int);
    if i == na {
        if i == nc {
            assert(sa.len() == 0 && sc.len() == 0);
            0
        } else {
            assert(sa.len() == 0 && sc.len() > 0);
            -1
        }
    } else {
        assert(sa.len() > 0 && sc.len() == 0);
        1
    }
}

fn range_eq(b: &[u8], lo: usize, hi: usize, c: &Vec<u8>) -> (r: bool)
    requires lo <= hi <= b@.len(),
    ensures r == (b@.subrange(lo as int, hi as int) == c@),
    no_unwind
{
    let ghost a = b@.subrange(lo as int, hi as int);
    let na = hi - lo;
    let nc = c.len();
    if na != nc {
        proof {
            assert(a.len() != c@.len());
        }
        return false;
    }
    let mut i: usize = 0;
    while i < na
        invariant
            lo <= hi <= b@.len(),
            na == hi - lo,
            a == b@.subrange(lo as int, hi as int),
            nc == c@.len(),
            na == nc,
            i <= na,
            forall|q: int| 0 <= q < i ==> #[trigger] a[q] == c@[q],
        decreases na - i,
    {
        if b[lo + i] != c[i] {
            proof {
                assert(a[i as int] != c@[i as int]);
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        assert(a =~= c@);
    }
    true
}

fn text_cmp_row(t: &TxtCol, j: usize, c: &Vec<u8>, Ghost(n): Ghost<nat>) -> (r: i8)
    requires txt_wf(*t, n), j < n,
    ensures r as int == lex_cmp(txt_row(*t, j as int), c@),
    no_unwind
{
    let b = txt_bytes_exec(t);
    let (lo, hi) = txt_bounds(t, j, Ghost(n));
    range_cmp(b, lo, hi, c)
}

fn text_eq_row(t: &TxtCol, j: usize, c: &Vec<u8>, Ghost(n): Ghost<nat>) -> (r: bool)
    requires txt_wf(*t, n), j < n,
    ensures r == (txt_row(*t, j as int) == c@),
    no_unwind
{
    let b = txt_bytes_exec(t);
    let (lo, hi) = txt_bounds(t, j, Ghost(n));
    range_eq(b, lo, hi, c)
}

/// `cmp_holds(op, lex_cmp(SUBSTRING(b[lo .. hi]), lit))` (`None` when `b[lo .. hi]` is not ASCII).
fn sub_cmp_range(b: &[u8], lo: usize, hi: usize, op: CmpOp, start: i128, end: Option<i128>, lit: &Vec<u8>) -> (r: Option<bool>)
    requires lo <= hi <= b@.len(), pos_ok(start), end matches Some(x) ==> pos_ok(x),
    ensures
        r matches Some(x) ==> x == cmp_holds(op, lex_cmp(sub_text(b@.subrange(lo as int, hi as int), start, end), lit@)),
    no_unwind
{
    if !crate::agent::expressions::text::literal_like_matcher::ascii_words(b, lo, hi) {
        return None;
    }
    let (p, q) = sub_bounds(hi - lo, start, end);
    let ghost row = b@.subrange(lo as int, hi as int);
    proof {
        lemma_sub_ascii(row, start as int, oend(end));
        assert(row.subrange(p as int, q as int) =~= b@.subrange(lo + p, lo + q));
        crate::bridge::equality::lemma_lex_cmp_zero(sub_text(row, start, end), lit@);
    }
    match op {
        CmpOp::Eq => Some(range_eq(b, lo + p, lo + q, lit)),
        CmpOp::Ne => Some(!range_eq(b, lo + p, lo + q, lit)),
        _ => Some(holds(op, range_cmp(b, lo + p, lo + q, lit))),
    }
}

/// A `SUBSTRING` comparison on row `j` (`None` when the row's text is not ASCII).
fn sub_row(t: &TxtCol, j: usize, op: CmpOp, start: i128, end: Option<i128>, lit: &Vec<u8>, Ghost(n): Ghost<nat>) -> (r: Option<bool>)
    requires txt_wf(*t, n), j < n, pos_ok(start), end matches Some(x) ==> pos_ok(x),
    ensures r matches Some(x) ==> x == cmp_holds(op, lex_cmp(sub_text(txt_row(*t, j as int), start, end), lit@)),
    no_unwind
{
    let b = txt_bytes_exec(t);
    let (lo, hi) = txt_bounds(t, j, Ghost(n));
    sub_cmp_range(b, lo, hi, op, start, end, lit)
}

pub open spec fn code2(x: Seq<u8>) -> int {
    (x[0] as int) * 256 + (x[1] as int)
}

pub open spec fn has_code(lits: Seq<Vec<u8>>, hi: int, c: int) -> bool {
    exists|q: int| 0 <= q < hi && #[trigger] code2(lits[q]@) == c
}

/// `tab` is the bitmap of the literals' 2-byte codes, and every literal has 2 bytes (opaque: keeps `leaf_wf` small).
#[verifier::opaque]
pub open spec fn tab_ok(tab: Seq<u64>, lits: Seq<Vec<u8>>) -> bool {
    &&& tab.len() == 1024
    &&& forall|q: int| 0 <= q < lits.len() ==> (#[trigger] lits[q])@.len() == 2
    &&& forall|c: int| 0 <= c < 65536 ==> #[trigger] bit(tab, c) == has_code(lits, lits.len() as int, c)
}

pub proof fn lemma_code2(x: Seq<u8>, y: Seq<u8>)
    requires x.len() == 2, y.len() == 2, code2(x) == code2(y),
    ensures x == y,
{
    let (x0, x1, y0, y1) = (x[0] as int, x[1] as int, y[0] as int, y[1] as int);
    assert(x0 == y0) by (nonlinear_arith)
        requires x0 * 256 + x1 == y0 * 256 + y1, 0 <= x1 < 256, 0 <= y1 < 256, 0 <= x0, 0 <= y0;
    assert(x =~= y);
}

/// The bitmap of the literals' 2-byte codes (empty when a literal does not have 2 bytes).
fn code_tab(lits: &Vec<Vec<u8>>) -> (tab: Vec<u64>)
    ensures tab@.len() != 0 ==> tab_ok(tab@, lits@),
{
    let nl = lits.len();
    let mut i: usize = 0;
    while i < nl
        invariant nl == lits@.len(), i <= nl, forall|q: int| 0 <= q < i ==> (#[trigger] lits@[q])@.len() == 2,
        decreases nl - i,
    {
        if lits[i].len() != 2 {
            return Vec::new();
        }
        i = i + 1;
    }
    let mut tab = zeros_u64(1024);
    proof {
        reveal(tab_ok);
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] bit(tab@, c) == has_code(lits@, 0, c) by {
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(c, 64);
            lemma_bit_zero((c % 64) as u64);
        }
    }
    i = 0;
    while i < nl
        invariant
            nl == lits@.len(),
            i <= nl,
            tab@.len() == 1024,
            forall|q: int| 0 <= q < nl ==> (#[trigger] lits@[q])@.len() == 2,
            forall|c: int| 0 <= c < 65536 ==> #[trigger] bit(tab@, c) == has_code(lits@, i as int, c),
        decreases nl - i,
    {
        let x = &lits[i];
        proof {
            assert(lits@[i as int]@.len() == 2);
        }
        let c = x[0] as usize * 256 + x[1] as usize;
        let wi = c / 64;
        let bi = (c % 64) as u64;
        let wd = tab[wi];
        let ghost before = tab@;
        tab[wi] = wd | (1u64 << bi);
        proof {
            assert(code2(lits@[i as int]@) == c as int);
            assert forall|c2: int| 0 <= c2 < 65536 implies #[trigger] bit(tab@, c2) == has_code(lits@, i + 1, c2) by {
                vstd::arithmetic::div_mod::lemma_mod_pos_bound(c2, 64);
                vstd::arithmetic::div_mod::lemma_mod_pos_bound(c as int, 64);
                assert(bit(before, c2) == has_code(lits@, i as int, c2));
                let j = (c2 % 64) as u64;
                if has_code(lits@, i + 1, c2) && !has_code(lits@, i as int, c2) {
                    let q = choose|q: int| 0 <= q < i + 1 && #[trigger] code2(lits@[q]@) == c2;
                    assert(q == i);
                }
                if has_code(lits@, i as int, c2) {
                    let q = choose|q: int| 0 <= q < i && #[trigger] code2(lits@[q]@) == c2;
                    assert(0 <= q < i + 1 && code2(lits@[q]@) == c2);
                }
                if c2 == c as int {
                    assert(0 <= i < i + 1 && code2(lits@[i as int]@) == c2);
                }
                if c2 / 64 == wi as int {
                    lemma_bit_set(wd, bi, j);
                    assert(tab@[c2 / 64] == wd | (1u64 << bi));
                    assert(before[c2 / 64] == wd);
                    if j == bi {
                        lemma_word_bit(c2, c as int);
                        assert(bit(tab@, c2));
                    } else {
                        assert(c2 != c as int);
                        assert(bit(tab@, c2) == bit(before, c2));
                    }
                } else {
                    assert(tab@[c2 / 64] == before[c2 / 64]);
                    assert(c2 != c as int);
                }
            }
        }
        i = i + 1;
    }
    tab
}

/// `in_rng(SUBSTRING(b[lo .. hi]), lits, 0, lits.len())` (`None` when `b[lo .. hi]` is not ASCII): the row's
/// substring bounds are computed once and compared with every literal.
fn sub_in_range(b: &[u8], lo: usize, hi: usize, start: i128, end: Option<i128>, lits: &Vec<Vec<u8>>, tab: &Vec<u64>)
    -> (r: Option<bool>)
    requires lo <= hi <= b@.len(), pos_ok(start), end matches Some(x) ==> pos_ok(x), tab@.len() != 0 ==> tab_ok(tab@, lits@),
    ensures
        r matches Some(x) ==> x == in_rng(sub_text(b@.subrange(lo as int, hi as int), start, end), lits@, 0, lits@.len() as int),
    no_unwind
{
    if !crate::agent::expressions::text::literal_like_matcher::ascii_words(b, lo, hi) {
        return None;
    }
    let (p, q) = sub_bounds(hi - lo, start, end);
    let ghost row = b@.subrange(lo as int, hi as int);
    let lp = lo + p;
    let lq = lo + q;
    let ghost x = b@.subrange(lp as int, lq as int);
    proof {
        lemma_sub_ascii(row, start as int, oend(end));
        assert(row.subrange(p as int, q as int) =~= x);
        assert(x == sub_text(row, start, end));
    }
    if tab.len() != 0 {
        // every literal has 2 bytes: one bitmap test of the substring's 2-byte code
        proof {
            reveal(tab_ok);
        }
        if lq - lp == 2 {
            let c = b[lp] as usize * 256 + b[lp + 1] as usize;
            let hit = (tab[c / 64] >> ((c % 64) as u64)) & 1u64 == 1u64;
            proof {
                assert(x.len() == 2 && x[0] == b@[lp as int] && x[1] == b@[lp + 1]);
                assert(code2(x) == c as int);
                assert(bit(tab@, c as int) == hit);
                assert(hit == has_code(lits@, lits@.len() as int, c as int));
                reveal(in_rng);
                if hit {
                    let q = choose|q: int| 0 <= q < lits@.len() && #[trigger] code2(lits@[q]@) == c as int;
                    assert(lits@[q]@.len() == 2);
                    lemma_code2(lits@[q]@, x);
                    assert(lits@[q]@ == x);
                } else {
                    assert forall|q: int| 0 <= q < lits@.len() implies (#[trigger] lits@[q])@ != x by {
                        if lits@[q]@ == x {
                            assert(code2(lits@[q]@) == c as int);
                        }
                    }
                }
            }
            return Some(hit);
        } else {
            proof {
                reveal(in_rng);
                assert forall|q: int| 0 <= q < lits@.len() implies (#[trigger] lits@[q])@ != x by {
                    assert(lits@[q]@.len() == 2);
                }
            }
            return Some(false);
        }
    }
    let nl = lits.len();
    let mut i: usize = 0;
    while i < nl
        invariant
            lp <= lq <= b@.len(),
            x == b@.subrange(lp as int, lq as int),
            x == sub_text(b@.subrange(lo as int, hi as int), start, end),
            nl == lits@.len(),
            i <= nl,
            forall|w: int| 0 <= w < i ==> (#[trigger] lits@[w])@ != x,
        decreases nl - i,
    {
        if range_eq(b, lp, lq, &lits[i]) {
            proof {
                assert(lits@[i as int]@ == x);
                reveal(in_rng);
            }
            return Some(true);
        }
        i = i + 1;
    }
    proof {
        reveal(in_rng);
    }
    Some(false)
}

/// A `SubIn` test on row `j` (`None` when the row's text is not ASCII).
fn sub_in_row(t: &TxtCol, j: usize, start: i128, end: Option<i128>, lits: &Vec<Vec<u8>>, tab: &Vec<u64>, Ghost(n): Ghost<nat>)
    -> (r: Option<bool>)
    requires txt_wf(*t, n), j < n, pos_ok(start), end matches Some(x) ==> pos_ok(x), tab@.len() != 0 ==> tab_ok(tab@, lits@),
    ensures r matches Some(x) ==> truth_of(x) == sub_in_lv(*t, start, end, lits@, j as int),
    no_unwind
{
    let b = txt_bytes_exec(t);
    let (lo, hi) = txt_bounds(t, j, Ghost(n));
    let r = sub_in_range(b, lo, hi, start, end, lits, tab);
    proof {
        reveal(sub_in_lv);
    }
    r
}

fn leaf_eval(l: &Leaf, j: usize, Ghost(n): Ghost<nat>) -> (r: Truth)
    requires leaf_wf(*l, n), j < n, !(*l is Like), !(*l is SubK), !(*l is SubIn),
    ensures r == lv(*l, j as int),
    no_unwind
{
    match l {
        Leaf::IntK { op, col, c, half } => {
            let x = icol_get(col, j);
            tr(holds(*op, ord_exec(x, *c, *half)))
        },
        Leaf::IntCC { op, x, y } => {
            let u = icol_get(x, j);
            let w = icol_get(y, j);
            let o: i8 = if u < w { -1 } else if u == w { 0 } else { 1 };
            tr(holds(*op, o))
        },
        Leaf::TextK { op, txt, lit } => {
            proof {
                crate::bridge::equality::lemma_lex_cmp_zero(txt_row(*txt, j as int), lit@);
            }
            match op {
                CmpOp::Eq => tr(text_eq_row(txt, j, lit, Ghost(n))),
                CmpOp::Ne => tr(!text_eq_row(txt, j, lit, Ghost(n))),
                _ => tr(holds(*op, text_cmp_row(txt, j, lit, Ghost(n)))),
            }
        },
        Leaf::Like { .. } => Truth::Unknown,
        Leaf::SubK { .. } => Truth::Unknown,
        Leaf::SubIn { .. } => Truth::Unknown,
        Leaf::Const(t) => *t,
        Leaf::Codes { codes, tab } => {
            let c = codes[j] as usize;
            tab[c]
        },
        Leaf::Bits { col, lo, bits, neg } => {
            let x = icol_get(col, j);
            let b = *lo as i128;
            let bv: &Vec<bool> = &**bits;
            let h = b + bv.len() as i128;
            let m = if x < b || x >= h { false } else { bv[(x - b) as usize] };
            tr(m != *neg)
        },
        Leaf::Nk(x) => nleaf_eval(x, j, Ghost(n)),
    }
}

/// The truth of a kernel without LIKE on row `j` (`no_unwind`: usable in worker bodies).
fn keval(k: &Kern, j: usize, Ghost(n): Ghost<nat>) -> (r: Truth)
    requires kern_wf(*k, n), j < n, !has_like(*k),
    ensures r == kv(*k, j as int),
    decreases k,
    no_unwind
{
    match k {
        Kern::Leaf(l) => leaf_eval(l, j, Ghost(n)),
        Kern::And(a, b) => {
            let x = keval(a, j, Ghost(n));
            match x {
                Truth::False => Truth::False,
                _ => t_and(x, keval(b, j, Ghost(n))),
            }
        },
        Kern::Or(a, b) => {
            let x = keval(a, j, Ghost(n));
            match x {
                Truth::True => Truth::True,
                _ => t_or(x, keval(b, j, Ghost(n))),
            }
        },
        Kern::Not(a) => t_not(keval(a, j, Ghost(n))),
    }
}

/// LIKE on row `j` (`None` when the row's text is not ASCII).
fn like_row(t: &TxtCol, j: usize, lp: &LikePattern, pre: usize, Ghost(n): Ghost<nat>) -> (r: Option<bool>)
    requires txt_wf(*t, n), j < n, like_pattern_wf(*lp), pre > 0 ==> pfx_ok(lp.pat@, lp.esc, pre as int),
    ensures r matches Some(x) ==> x == like_truth(*lp, txt_row(*t, j as int)),
    no_unwind
{
    let b = txt_bytes_exec(t);
    let (lo, hi) = txt_bounds(t, j, Ghost(n));
    if pre > 0 {
        // A prefix pattern: no pattern parsing per row.
        return like_prefix(lp, pre, b, lo, hi);
    }
    like_range(lp, b, lo, hi)
}

/// The truth of any kernel on row `j` (`None`: a LIKE row outside the ASCII fast path).
fn keval_s(k: &Kern, j: usize, Ghost(n): Ghost<nat>) -> (r: Option<Truth>)
    requires kern_wf(*k, n), j < n,
    ensures r matches Some(t) ==> t == kv(*k, j as int),
    decreases k,
    no_unwind
{
    match k {
        Kern::Leaf(l) => match l {
            Leaf::Like { txt, lp, pre } => {
                let m = like_row(txt, j, lp, *pre, Ghost(n))?;
                Some(tr(m))
            },
            Leaf::SubK { op, txt, start, end, lit } => {
                let m = sub_row(txt, j, *op, *start, *end, lit, Ghost(n))?;
                Some(tr(m))
            },
            Leaf::SubIn { txt, start, end, lits, tab } => {
                let m = sub_in_row(txt, j, *start, *end, lits, tab, Ghost(n))?;
                Some(tr(m))
            },
            _ => Some(leaf_eval(l, j, Ghost(n))),
        },
        Kern::And(a, b) => {
            let x = keval_s(a, j, Ghost(n))?;
            match x {
                Truth::False => Some(Truth::False),
                _ => {
                    let y = keval_s(b, j, Ghost(n))?;
                    Some(t_and(x, y))
                },
            }
        },
        Kern::Or(a, b) => {
            let x = keval_s(a, j, Ghost(n))?;
            match x {
                Truth::True => Some(Truth::True),
                _ => {
                    let y = keval_s(b, j, Ghost(n))?;
                    Some(t_or(x, y))
                },
            }
        },
        Kern::Not(a) => {
            let x = keval_s(a, j, Ghost(n))?;
            Some(t_not(x))
        },
    }
}

pub fn kern_par(k: &Kern) -> (r: bool)
    ensures r == !has_like(*k),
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
        Kern::And(a, b) => kern_par(a) && kern_par(b),
        Kern::Or(a, b) => kern_par(a) && kern_par(b),
        Kern::Not(a) => kern_par(a),
    }
}

// ------------------------------------------------------------------------------------------- id sequences

pub open spec fn filt(k: Kern, s: Seq<u32>) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let f = filt(k, s.drop_last());
        if kv(k, s.last() as int) == Truth::True { f.push(s.last()) } else { f }
    }
}

pub open spec fn rng(lo: int, hi: int) -> Seq<u32> {
    Seq::new((hi - lo) as nat, |i: int| (lo + i) as u32)
}

pub open spec fn incr(s: Seq<u32>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j]
}

pub proof fn lemma_filt_push(k: Kern, s: Seq<u32>, x: u32)
    ensures filt(k, s.push(x)) == if kv(k, x as int) == Truth::True { filt(k, s).push(x) } else { filt(k, s) },
{
    assert(s.push(x).drop_last() =~= s);
}

pub proof fn lemma_filt_add(k: Kern, a: Seq<u32>, b: Seq<u32>)
    ensures filt(k, a + b) == filt(k, a) + filt(k, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(filt(k, a) + filt(k, b) =~= filt(k, a));
    } else {
        let b1 = b.drop_last();
        let x = b.last();
        assert((a + b).drop_last() =~= a + b1);
        assert((a + b).last() == x);
        lemma_filt_add(k, a, b1);
        if kv(k, x as int) == Truth::True {
            assert((filt(k, a) + filt(k, b1)).push(x) =~= filt(k, a) + filt(k, b1).push(x));
        }
    }
}

pub proof fn lemma_filt_props(k: Kern, s: Seq<u32>)
    ensures
        forall|i: int| 0 <= i < filt(k, s).len() ==> s.contains(#[trigger] filt(k, s)[i]),
        forall|x: u32| #[trigger] filt(k, s).contains(x) <==> (s.contains(x) && kv(k, x as int) == Truth::True),
        incr(s) ==> incr(filt(k, s)),
    decreases s.len(),
{
    let f = filt(k, s);
    if s.len() > 0 {
        let s1 = s.drop_last();
        let x = s.last();
        let f1 = filt(k, s1);
        lemma_filt_props(k, s1);
        assert forall|i: int| 0 <= i < f.len() implies s.contains(#[trigger] f[i]) by {
            if i < f1.len() {
                assert(f[i] == f1[i]);
                assert(s1.contains(f1[i]));
                let w = choose|w: int| 0 <= w < s1.len() && s1[w] == f1[i];
                assert(s[w] == f1[i]);
            } else {
                assert(f[i] == x);
                assert(s[s.len() - 1] == x);
            }
        }
        assert forall|y: u32| #[trigger] f.contains(y) <==> (s.contains(y) && kv(k, y as int) == Truth::True) by {
            if f.contains(y) {
                let w = choose|w: int| 0 <= w < f.len() && f[w] == y;
                if w < f1.len() {
                    assert(f1[w] == y);
                    assert(f1.contains(y));
                    let v = choose|v: int| 0 <= v < s1.len() && s1[v] == y;
                    assert(s[v] == y);
                } else {
                    assert(y == x);
                    assert(s[s.len() - 1] == y);
                }
            }
            if s.contains(y) && kv(k, y as int) == Truth::True {
                let v = choose|v: int| 0 <= v < s.len() && s[v] == y;
                if v < s.len() - 1 {
                    assert(s1[v] == y);
                    assert(s1.contains(y));
                    assert(f1.contains(y));
                    let w = choose|w: int| 0 <= w < f1.len() && f1[w] == y;
                    assert(f[w] == y);
                } else {
                    assert(y == x);
                    assert(f[f.len() - 1] == y);
                }
            }
        }
        if incr(s) {
            assert(incr(s1));
            assert forall|i: int, j: int| 0 <= i < j < f.len() implies f[i] < f[j] by {
                if j < f1.len() {
                    assert(f[i] == f1[i] && f[j] == f1[j]);
                } else {
                    assert(f[j] == x);
                    assert(f[i] == f1[i]);
                    assert(s1.contains(f1[i]));
                    let w = choose|w: int| 0 <= w < s1.len() && s1[w] == f1[i];
                    assert(s[w] == s1[w]);
                    assert(s[s.len() - 1] == x);
                }
            }
        }
    }
}

pub proof fn lemma_rng_push(lo: int, j: int)
    requires lo <= j,
    ensures rng(lo, j + 1) == rng(lo, j).push(j as u32),
{
    assert(rng(lo, j + 1) =~= rng(lo, j).push(j as u32));
}

pub proof fn lemma_rng_split(a: int, b: int, c: int)
    requires a <= b <= c,
    ensures rng(a, b) + rng(b, c) == rng(a, c),
{
    assert(rng(a, b) + rng(b, c) =~= rng(a, c));
}

pub proof fn lemma_rng_sub(n: int, lo: int, hi: int)
    requires 0 <= lo <= hi <= n,
    ensures rng(0, n).subrange(lo, hi) == rng(lo, hi),
{
    assert(rng(0, n).subrange(lo, hi) =~= rng(lo, hi));
}

pub proof fn lemma_rng_ids(n: int)
    requires 0 <= n < 0x1_0000_0000,
    ensures
        incr(rng(0, n)),
        forall|x: u32| #[trigger] rng(0, n).contains(x) <==> (x as int) < n,
        forall|i: int| 0 <= i < n ==> #[trigger] rng(0, n)[i] as int == i,
{
    let s = rng(0, n);
    assert forall|x: u32| #[trigger] s.contains(x) <==> (x as int) < n by {
        if (x as int) < n {
            assert(s[x as int] == x);
        }
    }
}

// ------------------------------------------------------------------------------------------- scans

pub fn range_of(op: CmpOp, c: i128, half: bool) -> (r: (i128, i128, bool))
    ensures forall|x: i128| #[trigger] cmp_holds(op, ord_half(x as int, c as int, half)) == ((r.0 <= x && x <= r.1) != r.2),
    no_unwind
{
    if half {
        match op {
            CmpOp::Eq => (1, 0, false),
            CmpOp::Ne => (1, 0, true),
            CmpOp::Lt | CmpOp::Le => (i128::MIN, c, false),
            CmpOp::Gt | CmpOp::Ge => if c == i128::MAX { (1, 0, false) } else { (c + 1, i128::MAX, false) },
        }
    } else {
        match op {
            CmpOp::Eq => (c, c, false),
            CmpOp::Ne => (c, c, true),
            CmpOp::Lt => if c == i128::MIN { (1, 0, false) } else { (i128::MIN, c - 1, false) },
            CmpOp::Le => (i128::MIN, c, false),
            CmpOp::Gt => if c == i128::MAX { (1, 0, false) } else { (c + 1, i128::MAX, false) },
            CmpOp::Ge => (c, i128::MAX, false),
        }
    }
}

/// Scans the ids `lo .. hi` into `out[0 .. cnt]` (no allocation: usable in worker bodies).
fn scan_range(k: &Kern, n: usize, lo: usize, hi: usize, out: &mut Vec<u32>) -> (cnt: usize)
    requires
        kern_wf(*k, n as nat),
        !has_like(*k),
        lo <= hi <= n,
        n < NULL_ID,
        old(out)@.len() >= hi - lo,
    ensures
        final(out)@.len() == old(out)@.len(),
        cnt <= hi - lo,
        final(out)@.subrange(0, cnt as int) == filt(*k, rng(lo as int, hi as int)),
    no_unwind
{
    if crate::agent::filters::kernel_bitmasks::kern_maskable(k) {
        // 64-row pass masks of the whole kernel
        return crate::agent::filters::kernel_bitmasks::kmask_block(k, n, lo, hi, out, 0);
    }
    let mut cnt: usize = 0;
    let mut j: usize = lo;
    proof {
        assert(rng(lo as int, lo as int) =~= Seq::<u32>::empty());
        assert(out@.subrange(0, 0) =~= Seq::<u32>::empty());
    }
    while j < hi
        invariant
            kern_wf(*k, n as nat),
            !has_like(*k),
            lo <= j <= hi,
            hi <= n,
            n < NULL_ID,
            cnt <= j - lo,
            out@.len() == old(out)@.len(),
            out@.len() >= hi - lo,
            out@.subrange(0, cnt as int) == filt(*k, rng(lo as int, j as int)),
        decreases hi - j,
    {
        let t = keval(k, j, Ghost(n as nat));
        proof {
            lemma_rng_push(lo as int, j as int);
            lemma_filt_push(*k, rng(lo as int, j as int), j as u32);
        }
        match t {
            Truth::True => {
                let ghost before = out@;
                put(out, cnt, j as u32);
                proof {
                    assert(out@.subrange(0, cnt + 1) =~= before.subrange(0, cnt as int).push(j as u32));
                }
                cnt = cnt + 1;
            },
            _ => {},
        }
        j = j + 1;
    }
    cnt
}

/// Scans the ids `l[lo .. hi]` into `out[0 .. cnt]` (no allocation: usable in worker bodies).
fn scan_list(k: &Kern, n: usize, l: &Vec<u32>, lo: usize, hi: usize, out: &mut Vec<u32>) -> (cnt: usize)
    requires
        kern_wf(*k, n as nat),
        !has_like(*k),
        lo <= hi <= l@.len(),
        forall|i: int| 0 <= i < l@.len() ==> (#[trigger] l@[i] as int) < n,
        old(out)@.len() >= hi - lo,
    ensures
        final(out)@.len() == old(out)@.len(),
        cnt <= hi - lo,
        final(out)@.subrange(0, cnt as int) == filt(*k, l@.subrange(lo as int, hi as int)),
    no_unwind
{
    let mut cnt: usize = 0;
    let mut r: usize = lo;
    proof {
        assert(l@.subrange(lo as int, lo as int) =~= Seq::<u32>::empty());
        assert(out@.subrange(0, 0) =~= Seq::<u32>::empty());
    }
    while r < hi
        invariant
            kern_wf(*k, n as nat),
            !has_like(*k),
            lo <= r <= hi,
            hi <= l@.len(),
            forall|i: int| 0 <= i < l@.len() ==> (#[trigger] l@[i] as int) < n,
            cnt <= r - lo,
            out@.len() == old(out)@.len(),
            out@.len() >= hi - lo,
            out@.subrange(0, cnt as int) == filt(*k, l@.subrange(lo as int, r as int)),
        decreases hi - r,
    {
        let id = l[r];
        let t = keval(k, id as usize, Ghost(n as nat));
        proof {
            assert(l@.subrange(lo as int, r + 1) =~= l@.subrange(lo as int, r as int).push(id));
            lemma_filt_push(*k, l@.subrange(lo as int, r as int), id);
        }
        match t {
            Truth::True => {
                let ghost before = out@;
                put(out, cnt, id);
                proof {
                    assert(out@.subrange(0, cnt + 1) =~= before.subrange(0, cnt as int).push(id));
                }
                cnt = cnt + 1;
            },
            _ => {},
        }
        r = r + 1;
    }
    cnt
}

/// Scans the ids `lo .. hi` of any kernel into `out[0 .. cnt]` (`None`: a LIKE row outside the fast path; no
/// allocation: usable in worker bodies).
fn scan_range_s(k: &Kern, n: usize, lo: usize, hi: usize, out: &mut Vec<u32>) -> (r: Option<usize>)
    requires
        kern_wf(*k, n as nat),
        lo <= hi <= n,
        n < NULL_ID,
        old(out)@.len() >= hi - lo,
    ensures
        final(out)@.len() == old(out)@.len(),
        r matches Some(cnt) ==> cnt <= hi - lo && final(out)@.subrange(0, cnt as int) == filt(*k, rng(lo as int, hi as int)),
    no_unwind
{
    let mut cnt: usize = 0;
    let mut j: usize = lo;
    proof {
        assert(rng(lo as int, lo as int) =~= Seq::<u32>::empty());
        assert(out@.subrange(0, 0) =~= Seq::<u32>::empty());
    }
    while j < hi
        invariant
            kern_wf(*k, n as nat),
            lo <= j <= hi,
            hi <= n,
            n < NULL_ID,
            cnt <= j - lo,
            out@.len() == old(out)@.len(),
            out@.len() >= hi - lo,
            out@.subrange(0, cnt as int) == filt(*k, rng(lo as int, j as int)),
        decreases hi - j,
    {
        let t = match keval_s(k, j, Ghost(n as nat)) {
            Some(t) => t,
            None => {
                return None;
            },
        };
        proof {
            lemma_rng_push(lo as int, j as int);
            lemma_filt_push(*k, rng(lo as int, j as int), j as u32);
        }
        match t {
            Truth::True => {
                let ghost before = out@;
                put(out, cnt, j as u32);
                proof {
                    assert(out@.subrange(0, cnt + 1) =~= before.subrange(0, cnt as int).push(j as u32));
                }
                cnt = cnt + 1;
            },
            _ => {},
        }
        j = j + 1;
    }
    Some(cnt)
}

/// Scans the ids `l[lo .. hi]` of any kernel into `out[0 .. cnt]` (`None`: a LIKE row outside the fast path; no
/// allocation: usable in worker bodies).
fn scan_list_s(k: &Kern, n: usize, l: &Vec<u32>, lo: usize, hi: usize, out: &mut Vec<u32>) -> (r: Option<usize>)
    requires
        kern_wf(*k, n as nat),
        lo <= hi <= l@.len(),
        forall|i: int| 0 <= i < l@.len() ==> (#[trigger] l@[i] as int) < n,
        old(out)@.len() >= hi - lo,
    ensures
        final(out)@.len() == old(out)@.len(),
        r matches Some(cnt) ==> cnt <= hi - lo && final(out)@.subrange(0, cnt as int) == filt(*k, l@.subrange(lo as int, hi as int)),
    no_unwind
{
    let mut cnt: usize = 0;
    let mut r: usize = lo;
    proof {
        assert(l@.subrange(lo as int, lo as int) =~= Seq::<u32>::empty());
        assert(out@.subrange(0, 0) =~= Seq::<u32>::empty());
    }
    while r < hi
        invariant
            kern_wf(*k, n as nat),
            lo <= r <= hi,
            hi <= l@.len(),
            forall|i: int| 0 <= i < l@.len() ==> (#[trigger] l@[i] as int) < n,
            cnt <= r - lo,
            out@.len() == old(out)@.len(),
            out@.len() >= hi - lo,
            out@.subrange(0, cnt as int) == filt(*k, l@.subrange(lo as int, r as int)),
        decreases hi - r,
    {
        let id = l[r];
        let t = match keval_s(k, id as usize, Ghost(n as nat)) {
            Some(t) => t,
            None => {
                return None;
            },
        };
        proof {
            assert(l@.subrange(lo as int, r + 1) =~= l@.subrange(lo as int, r as int).push(id));
            lemma_filt_push(*k, l@.subrange(lo as int, r as int), id);
        }
        match t {
            Truth::True => {
                let ghost before = out@;
                put(out, cnt, id);
                proof {
                    assert(out@.subrange(0, cnt + 1) =~= before.subrange(0, cnt as int).push(id));
                }
                cnt = cnt + 1;
            },
            _ => {},
        }
        r = r + 1;
    }
    Some(cnt)
}

// ------------------------------------------------------------------------------------------- integer ranges

/// A closed range `[lo, hi]` of the integers of a column (its complement when `inv`).
pub struct IRange {
    pub col: NCol,
    pub lo: i128,
    pub hi: i128,
    pub inv: bool,
}

/// The integer ranges of a kernel's conjunction spine: every row on which the kernel is `True` lies in every range;
/// when `exact`, the rows in every range are exactly the rows on which the kernel is `True`.
pub struct RPlan {
    pub rs: Vec<IRange>,
    pub exact: bool,
}

pub open spec fn rhold(r: IRange, j: int) -> bool {
    (r.lo <= ncol_val(r.col, j) && ncol_val(r.col, j) <= r.hi) != r.inv
}

pub open spec fn seg_hold(rs: Seq<IRange>, a: int, b: int, j: int) -> bool {
    forall|q: int| a <= q < b ==> #[trigger] rhold(rs[q], j)
}

pub open spec fn coll_row(k: Kern, rs: Seq<IRange>, a: int, exact: bool, j: int) -> bool {
    &&& kv(k, j) == Truth::True ==> seg_hold(rs, a, rs.len() as int, j)
    &&& exact ==> (seg_hold(rs, a, rs.len() as int, j) ==> kv(k, j) == Truth::True)
}

pub open spec fn ranges_wf(rs: Seq<IRange>, n: nat) -> bool {
    forall|q: int| 0 <= q < rs.len() ==> ncol_len(#[trigger] rs[q].col) == n
}

pub open spec fn plan_ok(p: RPlan, k: Kern, n: nat) -> bool {
    &&& ranges_wf(p.rs@, n)
    &&& forall|j: int| 0 <= j < n ==> #[trigger] coll_row(k, p.rs@, 0, p.exact, j)
}

proof fn lemma_seg_join(r1: Seq<IRange>, r2: Seq<IRange>, a: int, b: int, j: int)
    requires 0 <= a <= b <= r1.len(), b <= r2.len(), r2.subrange(0, b) == r1.subrange(0, b),
    ensures
        seg_hold(r2, a, b, j) == seg_hold(r1, a, b, j),
        seg_hold(r2, a, r2.len() as int, j) == (seg_hold(r2, a, b, j) && seg_hold(r2, b, r2.len() as int, j)),
{
    assert forall|q: int| a <= q < b implies r2[q] == r1[q] by {
        let s1 = r1.subrange(0, b);
        let s2 = r2.subrange(0, b);
        assert(s2[q] == r2[q]);
        assert(s1[q] == r1[q]);
        assert(s2[q] == s1[q]);
    }
    if seg_hold(r2, a, b, j) {
        assert forall|q: int| a <= q < b implies #[trigger] rhold(r1[q], j) by {
            assert(rhold(r2[q], j));
        }
    }
    if seg_hold(r1, a, b, j) {
        assert forall|q: int| a <= q < b implies #[trigger] rhold(r2[q], j) by {
            assert(rhold(r1[q], j));
        }
    }
}

/// Collects the integer ranges of the conjunction spine of `k` after the ranges already in `rs`; `true` when they are
/// the whole kernel.
fn collect(k: &Kern, rs: &mut Vec<IRange>, Ghost(n): Ghost<nat>) -> (exact: bool)
    requires kern_wf(*k, n), ranges_wf(old(rs)@, n),
    ensures
        final(rs)@.len() >= old(rs)@.len(),
        final(rs)@.subrange(0, old(rs)@.len() as int) == old(rs)@,
        ranges_wf(final(rs)@, n),
        forall|j: int| 0 <= j < n ==> #[trigger] coll_row(*k, final(rs)@, old(rs)@.len() as int, exact, j),
    decreases k,
{
    let ghost r0 = rs@;
    match k {
        Kern::Leaf(Leaf::IntK { op, col, c, half }) => {
            let (a, b, inv) = range_of(*op, *c, *half);
            rs.push(IRange { col: ncol_copy(col), lo: a, hi: b, inv });
            proof {
                assert(rs@.subrange(0, r0.len() as int) =~= r0);
                assert forall|j: int| 0 <= j < n implies #[trigger] coll_row(*k, rs@, r0.len() as int, true, j) by {
                    let x: i128 = ncol_val(*col, j) as i128;
                    assert(x as int == ncol_val(*col, j));
                    assert(cmp_holds(*op, ord_half(x as int, *c as int, *half)) == ((a <= x && x <= b) != inv));
                    let rr = rs@[r0.len() as int];
                    if seg_hold(rs@, r0.len() as int, rs@.len() as int, j) {
                        assert(rhold(rr, j));
                    }
                    if kv(*k, j) == Truth::True {
                        assert forall|q: int| r0.len() <= q < rs@.len() implies #[trigger] rhold(rs@[q], j) by {
                            assert(q == r0.len());
                        }
                    }
                }
            }
            true
        },
        Kern::Leaf(Leaf::Const(Truth::True)) => {
            proof {
                assert(rs@.subrange(0, r0.len() as int) =~= r0);
            }
            true
        },
        Kern::Leaf(Leaf::Nk(NLeaf::NulK { op, col, valid, c, half })) => {
            // the range of the non-NULL slice: implied by the leaf, not exact (NULL rows lie in it too)
            let (a, b, inv) = range_of(*op, *c, *half);
            rs.push(IRange { col: ncol_copy(col), lo: a, hi: b, inv });
            proof {
                assert(rs@.subrange(0, r0.len() as int) =~= r0);
                reveal(nlv);
                reveal(nleaf_wf);
                assert(ncol_len(*col) == n);
                assert forall|q: int| 0 <= q < rs@.len() implies ncol_len(#[trigger] rs@[q].col) == n by {
                    if q < r0.len() {
                        assert(rs@[q] == r0[q]);
                    }
                }
                assert forall|j: int| 0 <= j < n implies #[trigger] coll_row(*k, rs@, r0.len() as int, false, j) by {
                    let x: i128 = ncol_val(*col, j) as i128;
                    assert(x as int == ncol_val(*col, j));
                    assert(cmp_holds(*op, ord_half(x as int, *c as int, *half)) == ((a <= x && x <= b) != inv));
                    if kv(*k, j) == Truth::True {
                        assert forall|q: int| r0.len() <= q < rs@.len() implies #[trigger] rhold(rs@[q], j) by {
                            assert(q == r0.len());
                        }
                    }
                }
            }
            false
        },
        Kern::And(ka, kb) => {
            let ea = collect(ka, rs, Ghost(n));
            let ghost r1 = rs@;
            let eb = collect(kb, rs, Ghost(n));
            let ghost r2 = rs@;
            let ghost ex = ea && eb;
            proof {
                assert(r2.subrange(0, r0.len() as int) =~= r0) by {
                    assert forall|q: int| 0 <= q < r0.len() implies r2.subrange(0, r0.len() as int)[q] == r0[q] by {
                        assert(r2.subrange(0, r1.len() as int)[q] == r1[q]);
                        assert(r1.subrange(0, r0.len() as int)[q] == r0[q]);
                    }
                }
                assert forall|j: int| 0 <= j < n implies #[trigger] coll_row(*k, r2, r0.len() as int, ex, j) by {
                    assert(coll_row(**ka, r1, r0.len() as int, ea, j));
                    assert(coll_row(**kb, r2, r1.len() as int, eb, j));
                    assert(r2.subrange(0, r1.len() as int) == r1.subrange(0, r1.len() as int)) by {
                        assert(r1.subrange(0, r1.len() as int) =~= r1);
                    }
                    lemma_seg_join(r1, r2, r0.len() as int, r1.len() as int, j);
                    assert(r1.subrange(r0.len() as int, r1.len() as int) == r1.subrange(r0.len() as int, r1.len() as int));
                }
            }
            ea && eb
        },
        _ => {
            proof {
                assert(rs@.subrange(0, r0.len() as int) =~= r0);
            }
            false
        },
    }
}

pub fn range_plan(k: &Kern, Ghost(n): Ghost<nat>) -> (p: RPlan)
    requires kern_wf(*k, n),
    ensures plan_ok(p, *k, n),
{
    let mut rs: Vec<IRange> = Vec::new();
    let exact = collect(k, &mut rs, Ghost(n));
    RPlan { rs, exact }
}

pub open spec fn rf1(r: IRange, s: Seq<u32>) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let f = rf1(r, s.drop_last());
        if rhold(r, s.last() as int) { f.push(s.last()) } else { f }
    }
}

pub open spec fn rfm(rs: Seq<IRange>, m: int, s: Seq<u32>) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let f = rfm(rs, m, s.drop_last());
        if seg_hold(rs, 0, m, s.last() as int) { f.push(s.last()) } else { f }
    }
}

proof fn lemma_rf1_push(r: IRange, s: Seq<u32>, x: u32)
    ensures rf1(r, s.push(x)) == if rhold(r, x as int) { rf1(r, s).push(x) } else { rf1(r, s) },
{
    assert(s.push(x).drop_last() =~= s);
}

proof fn lemma_rfm_step(rs: Seq<IRange>, m: int, s: Seq<u32>)
    requires 0 <= m < rs.len(),
    ensures rfm(rs, m + 1, s) == rf1(rs[m], rfm(rs, m, s)),
    decreases s.len(),
{
    if s.len() > 0 {
        let s1 = s.drop_last();
        let x = s.last();
        lemma_rfm_step(rs, m, s1);
        assert(seg_hold(rs, 0, m + 1, x as int) == (seg_hold(rs, 0, m, x as int) && rhold(rs[m], x as int))) by {
            if seg_hold(rs, 0, m, x as int) && rhold(rs[m], x as int) {
                assert forall|q: int| 0 <= q < m + 1 implies #[trigger] rhold(rs[q], x as int) by {
                    if q < m {
                        assert(rhold(rs[q], x as int));
                    }
                }
            }
        }
        if seg_hold(rs, 0, m, x as int) {
            lemma_rf1_push(rs[m], rfm(rs, m, s1), x);
        }
    }
}

proof fn lemma_rfm_zero(rs: Seq<IRange>, s: Seq<u32>)
    ensures rfm(rs, 0, s) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_rfm_zero(rs, s.drop_last());
        assert(s.drop_last().push(s.last()) =~= s);
    } else {
        assert(s =~= Seq::<u32>::empty());
    }
}

proof fn lemma_rf1_below(r: IRange, s: Seq<u32>, n: nat)
    requires ids_below(s, n),
    ensures ids_below(rf1(r, s), n), rf1(r, s).len() <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let s1 = s.drop_last();
        assert(ids_below(s1, n)) by {
            assert forall|i: int| 0 <= i < s1.len() implies (#[trigger] s1[i] as int) < n by {
                assert(s1[i] == s[i]);
            }
        }
        lemma_rf1_below(r, s1, n);
        assert(s[s.len() - 1] == s.last());
    }
}

proof fn lemma_rfm_exact(p: RPlan, k: Kern, n: nat, s: Seq<u32>)
    requires plan_ok(p, k, n), p.exact, ids_below(s, n),
    ensures rfm(p.rs@, p.rs@.len() as int, s) == filt(k, s),
    decreases s.len(),
{
    if s.len() > 0 {
        let s1 = s.drop_last();
        assert(ids_below(s1, n)) by {
            assert forall|i: int| 0 <= i < s1.len() implies (#[trigger] s1[i] as int) < n by {
                assert(s1[i] == s[i]);
            }
        }
        lemma_rfm_exact(p, k, n, s1);
        assert(s[s.len() - 1] == s.last());
        assert(coll_row(k, p.rs@, 0, p.exact, s.last() as int));
    }
}

proof fn lemma_filt_rfm(p: RPlan, k: Kern, n: nat, s: Seq<u32>)
    requires plan_ok(p, k, n), ids_below(s, n),
    ensures filt(k, rfm(p.rs@, p.rs@.len() as int, s)) == filt(k, s),
    decreases s.len(),
{
    if s.len() > 0 {
        let s1 = s.drop_last();
        let x = s.last();
        assert(ids_below(s1, n)) by {
            assert forall|i: int| 0 <= i < s1.len() implies (#[trigger] s1[i] as int) < n by {
                assert(s1[i] == s[i]);
            }
        }
        lemma_filt_rfm(p, k, n, s1);
        assert(s[s.len() - 1] == x);
        assert(coll_row(k, p.rs@, 0, p.exact, x as int));
        if seg_hold(p.rs@, 0, p.rs@.len() as int, x as int) {
            lemma_filt_push(k, rfm(p.rs@, p.rs@.len() as int, s1), x);
        }
    }
}

/// A range bound clamped to one step outside the `i32` values: the same comparisons with every `i32`.
pub open spec fn clamp32_of(x: int) -> int {
    if x < -2147483649 { -2147483649 } else if x > 2147483648 { 2147483648 } else { x }
}

/// `clamp32_of(x)` as an `i64` (a 32-bit column's range test in 64-bit arithmetic).
fn clamp32(x: i128) -> (r: i64)
    ensures r as int == clamp32_of(x as int),
    no_unwind
{
    if x < -2147483649 { -2147483649 } else if x > 2147483648 { 2147483648 } else { x as i64 }
}

pub open spec fn win_ok(l: int, wd: int, lo: int, hi: int, x: int) -> bool {
    (l <= x && x <= l + wd) == (lo <= x && x <= hi)
}

/// The window `[l, l + wd]` of a range `[clamp32_of(lo), clamp32_of(hi)]` (an empty range: a window above every
/// `i32`), so that one unsigned comparison tests it.
pub fn window32(lo: i128, hi: i128) -> (r: (i64, u64))
    ensures
        r.1 <= 0x1_0000_0001,
        -2147483649 <= r.0 <= 2147483648,
        forall|x: int| -2147483648 <= x <= 2147483647 ==> #[trigger] win_ok(r.0 as int, r.1 as int, lo as int, hi as int, x),
    no_unwind
{
    let l = clamp32(lo);
    let h = clamp32(hi);
    if l <= h { (l, (h - l) as u64) } else { (2147483648, 0) }
}

/// `x` lies in the window `[l, l + wd]` (one unsigned comparison: no branch).
pub fn in_window(x: i64, l: i64, wd: u64) -> (r: bool)
    requires
        -2147483648 <= x <= 2147483647,
        -2147483649 <= l <= 2147483648,
        wd <= 0x1_0000_0001,
    ensures r == (l <= x && x <= l + wd),
    no_unwind
{
    // Both shifted to non-negative values; a negative difference wraps above every window.
    let xu = (x + 2147483649) as u64;
    let lu = (l + 2147483649) as u64;
    let d = xu.wrapping_sub(lu);
    proof {
        if xu >= lu {
            assert(d as int == xu as int - lu as int);
        } else {
            assert(d as int == xu as int - lu as int + 0x1_0000_0000_0000_0000);
        }
    }
    d <= wd
}

/// The ids `src[b .. e]` in the range, written to `out[a .. a + c]` (one range test per id, no branch on the
/// outcome).
fn pass_first(r: &IRange, n: usize, list: Option<&Vec<u32>>, b: usize, e: usize, out: &mut Vec<u32>, a: usize) -> (c: usize)
    requires
        ncol_len(r.col) == n,
        b <= e <= src_of(list, n as nat).len(),
        ids_below(src_of(list, n as nat), n as nat),
        n < NULL_ID,
        a + (e - b) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        c <= e - b,
        final(out)@.subrange(0, a as int) == old(out)@.subrange(0, a as int),
        final(out)@.subrange(a as int, a + c) == rf1(*r, src_of(list, n as nat).subrange(b as int, e as int)),
    no_unwind
{
    let ghost src = src_of(list, n as nat);
    let ghost o0 = out@;
    let _ol = out.len();
    let lo = r.lo;
    let hi = r.hi;
    let inv = r.inv;
    let mut w: usize = 0;
    let mut i: usize = b;
    proof {
        assert(src.subrange(b as int, b as int) =~= Seq::<u32>::empty());
        assert(out@.subrange(a as int, a as int) =~= Seq::<u32>::empty());
    }
    match list {
        None => {
          if let NCol::I32(v) = &r.col {
            // A 32-bit column: the range test in 64-bit arithmetic on the stored integers.
            let (l, wd) = window32(lo, hi);
            while i < e
                invariant
                    ncol_len(r.col) == n,
                    r.col == NCol::I32(*v),
                    wd <= 0x1_0000_0001,
                    -2147483649 <= l <= 2147483648,
                    forall|x: int| -2147483648 <= x <= 2147483647 ==> #[trigger] win_ok(l as int, wd as int, lo as int, hi as int, x),
                    lo == r.lo,
                    hi == r.hi,
                    inv == r.inv,
                    list is None,
                    src == rng(0, n as int),
                    b <= i <= e,
                    e <= n,
                    n < NULL_ID,
                    w <= i - b,
                    a + (e - b) <= out@.len(),
                    out@.len() == o0.len(),
                    o0.len() <= usize::MAX,
                    o0 == old(out)@,
                    out@.subrange(0, a as int) == o0.subrange(0, a as int),
                    out@.subrange(a as int, a + w) == rf1(*r, src.subrange(b as int, i as int)),
                decreases e - i,
            {
                let id = i as u32;
                let x = v[i] as i64;
                let pass = in_window(x, l, wd) != inv;
                let ghost before = out@;
                put(out, a + w, id);
                proof {
                    assert(ncol_val(r.col, i as int) == v@[i as int] as int);
                    assert(win_ok(l as int, wd as int, lo as int, hi as int, v@[i as int] as int));
                    assert(pass == rhold(*r, i as int));
                    assert(src[i as int] == id);
                    assert(src.subrange(b as int, i + 1) =~= src.subrange(b as int, i as int).push(id));
                    lemma_rf1_push(*r, src.subrange(b as int, i as int), id);
                    assert(out@.subrange(0, a as int) =~= before.subrange(0, a as int));
                    if pass {
                        assert(out@.subrange(a as int, a + w + 1) =~= before.subrange(a as int, a + w).push(id));
                    } else {
                        assert(out@.subrange(a as int, a + w) =~= before.subrange(a as int, a + w));
                    }
                }
                w = w + if pass { 1usize } else { 0usize };
                i = i + 1;
            }
          } else {
            while i < e
                invariant
                    ncol_len(r.col) == n,
                    lo == r.lo,
                    hi == r.hi,
                    inv == r.inv,
                    list is None,
                    src == rng(0, n as int),
                    b <= i <= e,
                    e <= n,
                    n < NULL_ID,
                    w <= i - b,
                    a + (e - b) <= out@.len(),
                    out@.len() == o0.len(),
                    o0.len() <= usize::MAX,
                    o0 == old(out)@,
                    out@.subrange(0, a as int) == o0.subrange(0, a as int),
                    out@.subrange(a as int, a + w) == rf1(*r, src.subrange(b as int, i as int)),
                decreases e - i,
            {
                let id = i as u32;
                let x = icol_get(&r.col, i);
                let pass = (lo <= x && x <= hi) != inv;
                let ghost before = out@;
                put(out, a + w, id);
                proof {
                    assert(src[i as int] == id);
                    assert(src.subrange(b as int, i + 1) =~= src.subrange(b as int, i as int).push(id));
                    lemma_rf1_push(*r, src.subrange(b as int, i as int), id);
                    assert(out@.subrange(0, a as int) =~= before.subrange(0, a as int));
                    if pass {
                        assert(out@.subrange(a as int, a + w + 1) =~= before.subrange(a as int, a + w).push(id));
                    } else {
                        assert(out@.subrange(a as int, a + w) =~= before.subrange(a as int, a + w));
                    }
                }
                w = w + if pass { 1usize } else { 0usize };
                i = i + 1;
            }
          }
        },
        Some(l) => {
            while i < e
                invariant
                    ncol_len(r.col) == n,
                    lo == r.lo,
                    hi == r.hi,
                    inv == r.inv,
                    src == l@,
                    ids_below(src, n as nat),
                    b <= i <= e,
                    e <= l@.len(),
                    w <= i - b,
                    a + (e - b) <= out@.len(),
                    out@.len() == o0.len(),
                    o0.len() <= usize::MAX,
                    o0 == old(out)@,
                    out@.subrange(0, a as int) == o0.subrange(0, a as int),
                    out@.subrange(a as int, a + w) == rf1(*r, src.subrange(b as int, i as int)),
                decreases e - i,
            {
                let id = l[i];
                proof {
                    assert((src[i as int] as int) < n);
                }
                let x = icol_get(&r.col, id as usize);
                let pass = (lo <= x && x <= hi) != inv;
                let ghost before = out@;
                put(out, a + w, id);
                proof {
                    assert(src.subrange(b as int, i + 1) =~= src.subrange(b as int, i as int).push(id));
                    lemma_rf1_push(*r, src.subrange(b as int, i as int), id);
                    assert(out@.subrange(0, a as int) =~= before.subrange(0, a as int));
                    if pass {
                        assert(out@.subrange(a as int, a + w + 1) =~= before.subrange(a as int, a + w).push(id));
                    } else {
                        assert(out@.subrange(a as int, a + w) =~= before.subrange(a as int, a + w));
                    }
                }
                w = w + if pass { 1usize } else { 0usize };
                i = i + 1;
            }
        },
    }
    w
}

/// The ids `ls = out[a .. a + c]` in the range, compacted in place to `out[a .. a + w]`.
fn pass_next(r: &IRange, n: usize, out: &mut Vec<u32>, a: usize, c: usize, Ghost(ls): Ghost<Seq<u32>>) -> (w: usize)
    requires
        ncol_len(r.col) == n,
        a + c <= old(out)@.len(),
        old(out)@.subrange(a as int, a + c) == ls,
        ids_below(ls, n as nat),
    ensures
        final(out)@.len() == old(out)@.len(),
        w <= c,
        final(out)@.subrange(0, a as int) == old(out)@.subrange(0, a as int),
        final(out)@.subrange(a as int, a + w) == rf1(*r, ls),
    no_unwind
{
    let ghost o0 = out@;
    let _ol = out.len();
    let lo = r.lo;
    let hi = r.hi;
    let inv = r.inv;
    let mut w: usize = 0;
    let mut i: usize = 0;
    proof {
        assert(ls.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(out@.subrange(a as int, a as int) =~= Seq::<u32>::empty());
    }
  if let NCol::I32(v) = &r.col {
    // A 32-bit column: the range test in 64-bit arithmetic on the stored integers.
    let (l, wd) = window32(lo, hi);
    while i < c
        invariant
            ncol_len(r.col) == n,
            r.col == NCol::I32(*v),
            wd <= 0x1_0000_0001,
            -2147483649 <= l <= 2147483648,
            forall|x: int| -2147483648 <= x <= 2147483647 ==> #[trigger] win_ok(l as int, wd as int, lo as int, hi as int, x),
            lo == r.lo,
            hi == r.hi,
            inv == r.inv,
            ls.len() == c,
            ids_below(ls, n as nat),
            i <= c,
            w <= i,
            a + c <= out@.len(),
            out@.len() == o0.len(),
            o0.len() <= usize::MAX,
            o0 == old(out)@,
            out@.subrange(0, a as int) == o0.subrange(0, a as int),
            forall|q: int| i <= q < c ==> #[trigger] out@[a + q] == ls[q],
            out@.subrange(a as int, a + w) == rf1(*r, ls.subrange(0, i as int)),
        decreases c - i,
    {
        let id = out[a + i];
        proof {
            assert(id == ls[i as int]);
            assert((ls[i as int] as int) < n);
        }
        let x = v[id as usize] as i64;
        let pass = in_window(x, l, wd) != inv;
        let ghost before = out@;
        put(out, a + w, id);
        proof {
            assert(ncol_val(r.col, id as int) == v@[id as int] as int);
            assert(win_ok(l as int, wd as int, lo as int, hi as int, v@[id as int] as int));
            assert(pass == rhold(*r, id as int));
            assert(ls.subrange(0, i + 1) =~= ls.subrange(0, i as int).push(id));
            lemma_rf1_push(*r, ls.subrange(0, i as int), id);
            assert(out@.subrange(0, a as int) =~= before.subrange(0, a as int));
            if pass {
                assert(out@.subrange(a as int, a + w + 1) =~= before.subrange(a as int, a + w).push(id));
            } else {
                assert(out@.subrange(a as int, a + w) =~= before.subrange(a as int, a + w));
            }
            assert forall|q: int| i + 1 <= q < c implies #[trigger] out@[a + q] == ls[q] by {
                assert(before[a + q] == ls[q]);
            }
        }
        w = w + if pass { 1usize } else { 0usize };
        i = i + 1;
    }
  } else {
    while i < c
        invariant
            ncol_len(r.col) == n,
            lo == r.lo,
            hi == r.hi,
            inv == r.inv,
            ls.len() == c,
            ids_below(ls, n as nat),
            i <= c,
            w <= i,
            a + c <= out@.len(),
            out@.len() == o0.len(),
            o0.len() <= usize::MAX,
            o0 == old(out)@,
            out@.subrange(0, a as int) == o0.subrange(0, a as int),
            forall|q: int| i <= q < c ==> #[trigger] out@[a + q] == ls[q],
            out@.subrange(a as int, a + w) == rf1(*r, ls.subrange(0, i as int)),
        decreases c - i,
    {
        let id = out[a + i];
        proof {
            assert(id == ls[i as int]);
            assert((ls[i as int] as int) < n);
        }
        let x = icol_get(&r.col, id as usize);
        let pass = (lo <= x && x <= hi) != inv;
        let ghost before = out@;
        put(out, a + w, id);
        proof {
            assert(ls.subrange(0, i + 1) =~= ls.subrange(0, i as int).push(id));
            lemma_rf1_push(*r, ls.subrange(0, i as int), id);
            assert(out@.subrange(0, a as int) =~= before.subrange(0, a as int));
            if pass {
                assert(out@.subrange(a as int, a + w + 1) =~= before.subrange(a as int, a + w).push(id));
            } else {
                assert(out@.subrange(a as int, a + w) =~= before.subrange(a as int, a + w));
            }
            assert forall|q: int| i + 1 <= q < c implies #[trigger] out@[a + q] == ls[q] by {
                assert(before[a + q] == ls[q]);
            }
        }
        w = w + if pass { 1usize } else { 0usize };
        i = i + 1;
    }
  }
    proof {
        assert(ls.subrange(0, c as int) =~= ls);
    }
    w
}

/// The ids `ls = out[a .. a + c]` on which the kernel is `True`, compacted in place to `out[a .. a + w]` (`None`:
/// a LIKE or SUBSTRING row outside the fast path; never when `plain`).
fn pass_kern(k: &Kern, plain: bool, n: usize, out: &mut Vec<u32>, a: usize, c: usize, Ghost(ls): Ghost<Seq<u32>>)
    -> (r: Option<usize>)
    requires
        kern_wf(*k, n as nat),
        plain == !has_like(*k),
        a + c <= old(out)@.len(),
        old(out)@.subrange(a as int, a + c) == ls,
        ids_below(ls, n as nat),
    ensures
        final(out)@.len() == old(out)@.len(),
        plain ==> r is Some,
        r matches Some(w) ==> w <= c && final(out)@.subrange(0, a as int) == old(out)@.subrange(0, a as int)
            && final(out)@.subrange(a as int, a + w) == filt(*k, ls),
    no_unwind
{
    let ghost o0 = out@;
    let _ol = out.len();
    let mut w: usize = 0;
    let mut i: usize = 0;
    proof {
        assert(ls.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(out@.subrange(a as int, a as int) =~= Seq::<u32>::empty());
    }
    while i < c
        invariant
            kern_wf(*k, n as nat),
            plain == !has_like(*k),
            ls.len() == c,
            ids_below(ls, n as nat),
            i <= c,
            w <= i,
            a + c <= out@.len(),
            out@.len() == o0.len(),
            o0.len() <= usize::MAX,
            o0 == old(out)@,
            out@.subrange(0, a as int) == o0.subrange(0, a as int),
            forall|q: int| i <= q < c ==> #[trigger] out@[a + q] == ls[q],
            out@.subrange(a as int, a + w) == filt(*k, ls.subrange(0, i as int)),
        decreases c - i,
    {
        let id = out[a + i];
        proof {
            assert(id == ls[i as int]);
            assert((ls[i as int] as int) < n);
        }
        let t = if plain {
            keval(k, id as usize, Ghost(n as nat))
        } else {
            match keval_s(k, id as usize, Ghost(n as nat)) {
                Some(t) => t,
                None => {
                    return None;
                },
            }
        };
        let pass = match t {
            Truth::True => true,
            _ => false,
        };
        let ghost before = out@;
        put(out, a + w, id);
        proof {
            assert(ls.subrange(0, i + 1) =~= ls.subrange(0, i as int).push(id));
            lemma_filt_push(*k, ls.subrange(0, i as int), id);
            assert(out@.subrange(0, a as int) =~= before.subrange(0, a as int));
            if pass {
                assert(out@.subrange(a as int, a + w + 1) =~= before.subrange(a as int, a + w).push(id));
            } else {
                assert(out@.subrange(a as int, a + w) =~= before.subrange(a as int, a + w));
            }
            assert forall|q: int| i + 1 <= q < c implies #[trigger] out@[a + q] == ls[q] by {
                assert(before[a + q] == ls[q]);
            }
        }
        w = w + if pass { 1usize } else { 0usize };
        i = i + 1;
    }
    proof {
        assert(ls.subrange(0, c as int) =~= ls);
    }
    Some(w)
}

/// Rows per block of a range-plan scan.
const BLOCK: usize = 4096;

/// The rows of one block `src[b .. e]` on which the kernel is `True`, written to `out[a .. a + c]`: the plan's ranges
/// one pass each, then the kernel on the survivors unless the plan is exact.
fn plan_block(k: &Kern, p: &RPlan, plain: bool, n: usize, list: Option<&Vec<u32>>, b: usize, e: usize,
    out: &mut Vec<u32>, a: usize) -> (r: Option<usize>)
    requires
        kern_wf(*k, n as nat),
        plan_ok(*p, *k, n as nat),
        p.rs@.len() >= 1,
        plain == !has_like(*k),
        b <= e <= src_of(list, n as nat).len(),
        ids_below(src_of(list, n as nat), n as nat),
        n < NULL_ID,
        a + (e - b) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        plain ==> r is Some,
        r matches Some(c) ==> c <= e - b && final(out)@.subrange(0, a as int) == old(out)@.subrange(0, a as int)
            && final(out)@.subrange(a as int, a + c) == filt(*k, src_of(list, n as nat).subrange(b as int, e as int)),
    no_unwind
{
    let ghost src = src_of(list, n as nat);
    let ghost seg = src.subrange(b as int, e as int);
    let ghost rs = p.rs@;
    let ghost o0 = out@;
    match list {
        None => {
            if crate::agent::filters::kernel_bitmasks::kern_maskable(k) {
                // consecutive rows: 64-row pass masks of the whole kernel
                let c = crate::agent::filters::kernel_bitmasks::kmask_block(k, n, b, e, out, a);
                proof {
                    assert(seg =~= rng(b as int, e as int));
                }
                return Some(c);
            }
        },
        Some(_) => {},
    }
    let _ol = out.len();
    let nr = p.rs.len();
    proof {
        assert(ids_below(seg, n as nat)) by {
            assert forall|i: int| 0 <= i < seg.len() implies (#[trigger] seg[i] as int) < n by {
                assert(seg[i] == src[b + i]);
            }
        }
    }
    let mut c = pass_first(&p.rs[0], n, list, b, e, out, a);
    proof {
        lemma_rfm_zero(rs, seg);
        lemma_rfm_step(rs, 0, seg);
        lemma_rf1_below(rs[0], seg, n as nat);
    }
    let mut q: usize = 1;
    while q < nr
        invariant
            nr == p.rs@.len(),
            rs == p.rs@,
            ranges_wf(rs, n as nat),
            1 <= q <= nr,
            c <= e - b,
            a + (e - b) <= out@.len(),
            out@.len() == o0.len(),
            o0.len() <= usize::MAX,
            o0 == old(out)@,
            out@.subrange(0, a as int) == o0.subrange(0, a as int),
            out@.subrange(a as int, a + c) == rfm(rs, q as int, seg),
            ids_below(rfm(rs, q as int, seg), n as nat),
        decreases nr - q,
    {
        let ghost ls = out@.subrange(a as int, a + c);
        let ghost before = out@;
        let c2 = pass_next(&p.rs[q], n, out, a, c, Ghost(ls));
        proof {
            lemma_rfm_step(rs, q as int, seg);
            lemma_rf1_below(rs[q as int], ls, n as nat);
        }
        c = c2;
        q = q + 1;
    }
    if p.exact {
        proof {
            lemma_rfm_exact(*p, *k, n as nat, seg);
        }
        Some(c)
    } else {
        let ghost ls = out@.subrange(a as int, a + c);
        let c2 = pass_kern(k, plain, n, out, a, c, Ghost(ls))?;
        proof {
            lemma_filt_rfm(*p, *k, n as nat, seg);
        }
        Some(c2)
    }
}

/// Scans the ids `src[lo .. hi]` block by block with the range plan into `out[0 .. cnt]` (`None`: a LIKE or
/// SUBSTRING row outside the fast path, never when `plain`; no allocation: usable in worker bodies).
fn scan_plan(k: &Kern, p: &RPlan, plain: bool, n: usize, list: Option<&Vec<u32>>, lo: usize, hi: usize,
    out: &mut Vec<u32>) -> (r: Option<usize>)
    requires
        kern_wf(*k, n as nat),
        plan_ok(*p, *k, n as nat),
        p.rs@.len() >= 1,
        plain == !has_like(*k),
        lo <= hi <= src_of(list, n as nat).len(),
        ids_below(src_of(list, n as nat), n as nat),
        n < NULL_ID,
        old(out)@.len() >= hi - lo,
    ensures
        final(out)@.len() == old(out)@.len(),
        plain ==> r is Some,
        r matches Some(cnt) ==> cnt <= hi - lo
            && final(out)@.subrange(0, cnt as int) == filt(*k, src_of(list, n as nat).subrange(lo as int, hi as int)),
    no_unwind
{
    let ghost src = src_of(list, n as nat);
    let ghost o0 = out@;
    let _ol = out.len();
    let mut cnt: usize = 0;
    let mut b: usize = lo;
    proof {
        assert(src.subrange(lo as int, lo as int) =~= Seq::<u32>::empty());
        assert(out@.subrange(0, 0) =~= Seq::<u32>::empty());
    }
    while b < hi
        invariant
            kern_wf(*k, n as nat),
            plan_ok(*p, *k, n as nat),
            p.rs@.len() >= 1,
            plain == !has_like(*k),
            src == src_of(list, n as nat),
            lo <= b <= hi,
            hi <= src.len(),
            ids_below(src, n as nat),
            n < NULL_ID,
            cnt <= b - lo,
            out@.len() == o0.len(),
            o0.len() <= usize::MAX,
            o0 == old(out)@,
            out@.len() >= hi - lo,
            out@.subrange(0, cnt as int) == filt(*k, src.subrange(lo as int, b as int)),
        decreases hi - b,
    {
        let e = if hi - b > BLOCK { b + BLOCK } else { hi };
        let ghost before = out@;
        let c = match plan_block(k, p, plain, n, list, b, e, out, cnt) {
            Some(c) => c,
            None => {
                return None;
            },
        };
        proof {
            let s1 = src.subrange(lo as int, b as int);
            let s2 = src.subrange(b as int, e as int);
            assert(src.subrange(lo as int, e as int) =~= s1 + s2);
            lemma_filt_add(*k, s1, s2);
            assert(out@.subrange(0, cnt as int) == before.subrange(0, cnt as int)) by {
                assert(out@.subrange(0, cnt as int) =~= out@.subrange(0, cnt as int).subrange(0, cnt as int));
            }
            assert(out@.subrange(0, cnt + c) =~= out@.subrange(0, cnt as int) + out@.subrange(cnt as int, cnt + c));
        }
        cnt = cnt + c;
        b = e;
    }
    Some(cnt)
}

/// The source of a scan: the ids `0 .. n`, or a candidate list.
pub open spec fn src_of(list: Option<&Vec<u32>>, n: nat) -> Seq<u32> {
    match list {
        None => rng(0, n as int),
        Some(l) => l@,
    }
}

/// The source of a parallel scan (the candidate list shared by the tasks).
pub open spec fn src_arc(list: Option<Arc<Vec<u32>>>, n: nat) -> Seq<u32> {
    match list {
        None => rng(0, n as int),
        Some(l) => l@,
    }
}

pub open spec fn ids_below(s: Seq<u32>, n: nat) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i] as int) < n
}

/// One worker task: the ids `lo .. hi` of the source, filtered into `out[0 .. cnt]` (output `(out, cnt, ok)`;
/// `ok == false`: a LIKE row outside the fast path, the scan fails).
pub struct ScanTask {
    pub kern: Arc<Kern>,
    pub plan: Arc<RPlan>,
    pub n: usize,
    pub list: Option<Arc<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub out: Vec<u32>,
}

pub open spec fn task_pre(kern: Kern, plan: RPlan, n: usize, list: Option<Arc<Vec<u32>>>, lo: usize, hi: usize, out: Seq<u32>) -> bool {
    &&& kern_wf(kern, n as nat)
    &&& plan_ok(plan, kern, n as nat)
    &&& n < NULL_ID
    &&& lo <= hi <= src_arc(list, n as nat).len()
    &&& ids_below(src_arc(list, n as nat), n as nat)
    &&& out.len() >= hi - lo
}

impl WorkerTask for ScanTask {
    type Output = (Vec<u32>, usize, bool);

    open spec fn pre(&self) -> bool {
        task_pre(*self.kern, *self.plan, self.n, self.list, self.lo, self.hi, self.out@)
    }

    open spec fn post(&self, r: (Vec<u32>, usize, bool)) -> bool {
        r.2 ==> {
            &&& r.1 <= r.0@.len()
            &&& r.0@.subrange(0, r.1 as int) == filt(*self.kern, src_arc(self.list, self.n as nat).subrange(self.lo as int, self.hi as int))
        }
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (r: (Vec<u32>, usize, bool)) {
        let ScanTask { kern, plan, n, list, lo, hi, out } = self;
        let mut out = out;
        let kr: &Kern = &*kern;
        let pr: &RPlan = &*plan;
        let plain = kern_par(kr);
        let ranged = pr.rs.len() > 0;
        match list {
            None => {
                proof {
                    lemma_rng_sub(n as int, lo as int, hi as int);
                }
                if ranged {
                    match scan_plan(kr, pr, plain, n, None, lo, hi, &mut out) {
                        Some(cnt) => (out, cnt, true),
                        None => (out, 0, false),
                    }
                } else if plain {
                    let cnt = scan_range(kr, n, lo, hi, &mut out);
                    (out, cnt, true)
                } else {
                    match scan_range_s(kr, n, lo, hi, &mut out) {
                        Some(cnt) => (out, cnt, true),
                        None => (out, 0, false),
                    }
                }
            },
            Some(l) => {
                let lr: &Vec<u32> = &*l;
                if ranged {
                    match scan_plan(kr, pr, plain, n, Some(lr), lo, hi, &mut out) {
                        Some(cnt) => (out, cnt, true),
                        None => (out, 0, false),
                    }
                } else if plain {
                    let cnt = scan_list(kr, n, lr, lo, hi, &mut out);
                    (out, cnt, true)
                } else {
                    match scan_list_s(kr, n, lr, lo, hi, &mut out) {
                        Some(cnt) => (out, cnt, true),
                        None => (out, 0, false),
                    }
                }
            },
        }
    }
}

/// The kernel's rows of `lo .. hi` (a kernel without LIKE leaves) written to `out[0 .. cnt]`, as a scan task over
/// that range writes them (range plan when it has ranges).
pub fn scan_rows(k: &Kern, p: &RPlan, n: usize, lo: usize, hi: usize, out: &mut Vec<u32>) -> (cnt: usize)
    requires
        kern_wf(*k, n as nat),
        plan_ok(*p, *k, n as nat),
        !has_like(*k),
        lo <= hi <= n,
        n < NULL_ID,
        old(out)@.len() >= hi - lo,
    ensures
        final(out)@.len() == old(out)@.len(),
        cnt <= hi - lo,
        final(out)@.subrange(0, cnt as int) == filt(*k, rng(lo as int, hi as int)),
    no_unwind
{
    proof {
        lemma_rng_sub(n as int, lo as int, hi as int);
        lemma_rng_ids(n as int);
        assert(src_of(None, n as nat) == rng(0, n as int));
        assert(ids_below(rng(0, n as int), n as nat));
    }
    if p.rs.len() > 0 {
        match scan_plan(k, p, true, n, None, lo, hi, out) {
            Some(c) => c,
            None => 0,
        }
    } else {
        scan_range(k, n, lo, hi, out)
    }
}

/// `nt` tasks over contiguous chunks of the source, merged in task order.
fn scan_par(kern: Kern, plan: RPlan, n: usize, list: Option<Arc<Vec<u32>>>, m: usize, nt: usize, dispatch: &mut Dispatch)
    -> (r: Option<Vec<u32>>)
    requires
        kern_wf(kern, n as nat),
        plan_ok(plan, kern, n as nat),
        n < NULL_ID,
        1 <= nt <= MAX_WORKERS,
        nt <= m,
        m == src_arc(list, n as nat).len(),
        ids_below(src_arc(list, n as nat), n as nat),
    ensures
        r matches Some(v) ==> v@ == filt(kern, src_arc(list, n as nat)),
{
    let ghost kg = kern;
    let ghost pg = plan;
    let ghost src = src_arc(list, n as nat);
    let size = m / nt;
    proof {
        assert(size * nt <= m) by (nonlinear_arith) requires size == m / nt, nt >= 1, m >= 0;
    }
    let ka = Arc::new(kern);
    let pa = Arc::new(plan);
    let mut tasks: Vec<ScanTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            nt <= MAX_WORKERS,
            size * nt <= m,
            *ka == kg,
            *pa == pg,
            kern_wf(kg, n as nat),
            plan_ok(pg, kg, n as nat),
            n < NULL_ID,
            m == src.len(),
            src == src_arc(list, n as nat),
            ids_below(src, n as nat),
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& *tasks@[q].kern == kg
                &&& tasks@[q].n == n
                &&& tasks@[q].list == list
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, m as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, m as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, m as int);
            assert(i * size <= m) by (nonlinear_arith) requires i < nt, size * nt <= m, size >= 0;
            if i + 1 < nt {
                assert((i + 1) * size <= m) by (nonlinear_arith) requires i + 1 < nt, size * nt <= m, size >= 0;
            }
        }
        proof {
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
        }
        let lo = i * size;
        let hi = if i + 1 == nt { m } else { lo + size };
        proof {
            assert(lo as int == chunk_lo(i as int, size as int, nt as int, m as int));
            assert(hi as int == chunk_lo(i + 1, size as int, nt as int, m as int));
        }
        let out: Vec<u32> = crate::agent::support::zeroed_buffers::zv_u32(hi - lo);
        let lc = match &list {
            None => None,
            Some(a) => Some(a.clone()),
        };
        let task = ScanTask { kern: ka.clone(), plan: pa.clone(), n, list: lc, lo, hi, out };
        proof {
            assert(task.list == list);
            assert(task.pre());
        }
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => {
            return None;
        },
    };
    let mut res: Vec<u32> = Vec::with_capacity(m);
    let mut q: usize = 0;
    proof {
        assert(0 * size == 0) by (nonlinear_arith);
        assert(chunk_lo(0, size as int, nt as int, m as int) == 0);
        assert(src.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(res@ =~= filt(kg, src.subrange(0, 0)));
    }
    while q < nt
        invariant
            q <= nt,
            size * nt <= m,
            m == src.len(),
            outs@.len() == nt,
            ts.len() == nt,
            forall|j: int| 0 <= j < nt ==> (#[trigger] ts[j]).post(outs@[j]) && *ts[j].kern == kg && ts[j].n == n
                && ts[j].list == list
                && ts[j].lo == chunk_lo(j, size as int, nt as int, m as int)
                && ts[j].hi == chunk_lo(j + 1, size as int, nt as int, m as int),
            src == src_arc(list, n as nat),
            0 <= chunk_lo(q as int, size as int, nt as int, m as int) <= m,
            res@ == filt(kg, src.subrange(0, chunk_lo(q as int, size as int, nt as int, m as int))),
        decreases nt - q,
    {
        let o = &outs[q];
        if !o.2 {
            return None;
        }
        proof {
            assert(ts[q as int].post(outs@[q as int]));
            lemma_cbnd(q as int, size as int, nt as int, m as int);
        }
        let chunk = slice_subrange(o.0.as_slice(), 0, o.1);
        let ghost before = res@;
        res.extend_from_slice(chunk);
        proof {
            let a = chunk_lo(q as int, size as int, nt as int, m as int);
            let b = chunk_lo(q + 1, size as int, nt as int, m as int);
            assert(chunk@ == filt(kg, src.subrange(a, b)));
            assert forall|j: int| 0 <= j < chunk@.len() implies #[trigger] res@[before.len() + j] == chunk@[j] by {
                assert(vstd::pervasive::cloned::<u32>(chunk@[j], res@[before.len() + j]));
            }
            assert(res@ =~= before + chunk@);
            assert(src.subrange(0, a) + src.subrange(a, b) =~= src.subrange(0, b));
            lemma_filt_add(kg, src.subrange(0, a), src.subrange(a, b));
        }
        q = q + 1;
    }
    proof {
        assert(src.subrange(0, m as int) =~= src);
    }
    Some(res)
}

/// Serial scan into one preallocated buffer (`None`: a LIKE row outside the fast path).
fn scan_serial(k: &Kern, p: &RPlan, n: usize, list: Option<&Vec<u32>>, m: usize) -> (r: Option<Vec<u32>>)
    requires
        kern_wf(*k, n as nat),
        plan_ok(*p, *k, n as nat),
        n < NULL_ID,
        m == src_of(list, n as nat).len(),
        ids_below(src_of(list, n as nat), n as nat),
    ensures
        r matches Some(v) ==> v@ == filt(*k, src_of(list, n as nat)),
{
    let plain = kern_par(k);
    let mut out: Vec<u32> = vec![0u32; m];
    if p.rs.len() > 0 {
        let cnt = scan_plan(k, p, plain, n, list, 0, m, &mut out)?;
        out.truncate(cnt);
        proof {
            assert(src_of(list, n as nat).subrange(0, m as int) =~= src_of(list, n as nat));
        }
        return Some(out);
    }
    match list {
        None => {
            let cnt = if plain { scan_range(k, n, 0, n, &mut out) } else { scan_range_s(k, n, 0, n, &mut out)? };
            out.truncate(cnt);
            proof {
                assert(rng(0, n as int) =~= src_of(list, n as nat));
            }
            Some(out)
        },
        Some(l) => {
            let cnt = if plain { scan_list(k, n, l, 0, m, &mut out) } else { scan_list_s(k, n, l, 0, m, &mut out)? };
            out.truncate(cnt);
            proof {
                assert(l@.subrange(0, m as int) =~= l@);
            }
            Some(out)
        },
    }
}

fn copy_ids(l: &Vec<u32>) -> (r: Vec<u32>)
    ensures r@ == l@,
{
    let mut out: Vec<u32> = Vec::with_capacity(l.len());
    out.extend_from_slice(l.as_slice());
    proof {
        assert forall|j: int| 0 <= j < l@.len() implies #[trigger] out@[j] == l@[j] by {
            assert(vstd::pervasive::cloned::<u32>(l@[j], out@[j]));
        }
        assert(out@ =~= l@);
    }
    out
}

/// The filtered source, on the calling thread or on up to `workers` tasks (without LIKE: rows above 100k, chunks
/// of at least 32k; with LIKE, which costs more per row: rows above 32k, chunks of at least 8k).
fn run_scan(kern: Kern, n: usize, list: Option<&Vec<u32>>, workers: usize, dispatch: &mut Dispatch) -> (r: Option<Vec<u32>>)
    requires
        kern_wf(kern, n as nat),
        n < NULL_ID,
        1 <= workers <= MAX_WORKERS,
        ids_below(src_of(list, n as nat), n as nat),
    ensures
        r matches Some(v) ==> v@ == filt(kern, src_of(list, n as nat)),
{
    let m = match list {
        None => n,
        Some(l) => l.len(),
    };
    let plan = range_plan(&kern, Ghost(n as nat));
    let plain = kern_par(&kern);
    let min_rows: usize = if plain { 100_000 } else { 32_768 };
    if workers > 1 && m > min_rows {
        let mut nt = if plain { m / 32768 } else { m / 8192 };
        if nt > workers {
            nt = workers;
        }
        let shared: Option<Arc<Vec<u32>>> = match list {
            None => None,
            Some(l) => Some(Arc::new(copy_ids(l))),
        };
        proof {
            assert(src_arc(shared, n as nat) == src_of(list, n as nat));
        }
        scan_par(kern, plan, n, shared, m, nt, dispatch)
    } else {
        scan_serial(&kern, &plan, n, list, m)
    }
}

// ------------------------------------------------------------------------------------------- constants and columns

pub fn null_ids(n: usize) -> (r: Vec<u32>)
    ensures r@ == null_tuple(n as nat),
{
    let mut r: Vec<u32> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, r@.len() == i, forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == NULL_ID,
        decreases n - i,
    {
        r.push(NULL_ID);
        i = i + 1;
    }
    assert(r@ =~= null_tuple(n as nat));
    r
}

proof fn lemma_env_agree_ctx<'a, 'b>(db: Database, env: &Env<'a, 'b>, t1: Seq<u32>, t2: Seq<u32>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, t1),
        tuple_ok(db, env.inputs@, t2),
    ensures
        env_agree(env_row(db, env, t1), env_row(db, env, t2),
            skip_range(env.ctx@.len() as nat, (env.ctx@.len() + env.posmap@.len()) as nat)),
{
    let inputs = env.inputs@;
    let c0 = env.ctx@.len();
    lemma_tuple_row_k(db, inputs, t1, inputs.len());
    lemma_tuple_row_k(db, inputs, t2, inputs.len());
    let x = env_row(db, env, t1);
    let y = env_row(db, env, t2);
    let a = svals_view(env.ctx@);
    let r = skip_range(c0 as nat, (c0 + env.posmap@.len()) as nat);
    assert(x.len() == y.len());
    assert forall|i: int| 0 <= i < x.len() && col_read_ok(i as nat, r) implies #[trigger] x[i] == y[i] by {
        assert(i < c0);
        assert(x[i] == a[i]);
        assert(y[i] == a[i]);
    }
}

fn const_val<'a, 'b>(env: &Env<'a, 'b>, e: &'a EExpr, Ghost(db): Ghost<Database>) -> (r: Option<SVal<'a>>)
    requires env_ok(env, db),
    ensures
        r matches Some(v) ==> sval_ok(v) && forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==>
            #[trigger] eval_expr(db, env_row(db, env, tup), view_expr(*e)) == Ok::<Val, SqlError>(v@),
{
    let c0 = env.ctx.len();
    let w = env.posmap.len();
    if c0 > usize::MAX - w {
        return None;
    }
    if !expr_avoids(e, c0, c0 + w) {
        return None;
    }
    let nt = null_ids(env.inputs.len());
    proof {
        assert(tuple_ok(db, env.inputs@, nt@));
    }
    let v = ev_expr(e, env, &nt, Ghost(db))?;
    proof {
        let rd = skip_range(c0 as nat, (c0 + w) as nat);
        assert forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) implies
            #[trigger] eval_expr(db, env_row(db, env, tup), view_expr(*e)) == Ok::<Val, SqlError>(v@) by {
            lemma_env_agree_ctx(db, env, nt@, tup);
            assert(db_agree(db, db, rd));
            lemma_expr_local(db, db, env_row(db, env, nt@), env_row(db, env, tup), view_expr(*e), rd);
        }
    }
    Some(v)
}

fn col_of<'a, 'b>(env: &Env<'a, 'b>, k: usize, e: &EExpr) -> (r: Option<(usize, usize)>)
    ensures
        r matches Some((i, c)) ==> *e == EExpr::Col(i) && env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len()
            && env.posmap@[i - env.ctx@.len()] == (k, c),
{
    match e {
        EExpr::Col(i) => {
            let c0 = env.ctx.len();
            if *i < c0 || *i - c0 >= env.posmap.len() {
                return None;
            }
            let (kk, c) = env.posmap[*i - c0];
            if kk != k {
                return None;
            }
            Some((*i, c))
        },
        _ => None,
    }
}

proof fn lemma_single_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, id: u32)
    requires 0 <= k < env.inputs@.len(), (id as int) < input_len(db, &env.inputs@[k]),
    ensures tuple_ok(db, env.inputs@, single_tuple(env.inputs@.len() as nat, k, id)),
{
}

proof fn lemma_table_cell(tb: &Tables, db: Database, t: int, c: int, i: int)
    requires
        tables_ok(tb, db),
        0 <= t < TABLE_COUNT,
        0 <= c < table_width(t),
        0 <= i < db.tables[t].len(),
    ensures
        db.tables[t][i][c] == tcol_value(tb.cols@[t][c], i),
        tcol_wf(tb.cols@[t][c], db.tables[t].len() as int),
        tcol_len(tb.cols@[t][c]) == db.tables[t].len(),
        tb.cols@[t].len() == table_width(t),
        tb.rows@[t] == db.tables[t].len(),
{
    assert(table_ok(tb, db, t));
    lemma_tcol_len(tb.cols@[t][c], db.tables[t].len() as int);
}

proof fn lemma_col_pos<'a, 'b>(env: &Env<'a, 'b>, k: usize, i: int, c: usize)
    requires
        posmap_ok(env.posmap@, env.inputs@),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k, c),
    ensures
        k < env.inputs@.len(),
        c < input_width(&env.inputs@[k as int]),
{
    let p = i - env.ctx@.len();
    let (kk, cc) = env.posmap@[p];
    assert(kk < env.inputs@.len() && cc < input_width(&env.inputs@[kk as int]));
}

#[verifier::spinoff_prover]
proof fn lemma_col_cell<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, t: int, i: int, c: int, id: u32)
    requires
        env_ok(env, db),
        0 <= k < env.inputs@.len(),
        env.inputs@[k] is Base,
        env.inputs@[k]->Base_0 == t,
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k as usize, c as usize),
        0 <= c <= usize::MAX,
        0 <= k <= usize::MAX,
        (id as int) < db.tables[t].len(),
    ensures
        0 <= c < table_width(t),
        0 <= t < TABLE_COUNT,
        eval_expr(db, env_row(db, env, single_tuple(env.inputs@.len() as nat, k, id)), Expr::Col(i as nat))
            == Ok::<Val, SqlError>(tcol_value(env.tabs.cols@[t][c], id as int)),
{
    let inputs = env.inputs@;
    let tup = single_tuple(inputs.len() as nat, k, id);
    assert(input_wf(db, &inputs[k]));
    lemma_col_pos(env, k as usize, i, c as usize);
    lemma_single_ok(db, env, k, id);
    lemma_env_col(db, env, tup, i);
    assert(tup[k] == id);
    assert(slot_row(db, &inputs[k], id) == db.tables[t][id as int]);
    lemma_table_cell(env.tabs, db, t, c, id as int);
}

// ------------------------------------------------------------------------------------------- compiling comparisons

proof fn lemma_ord_shift(x: int, o: int, c: int, half: bool)
    ensures ord_half(x - o, c, half) == ord_half(x, c + o, half),
{
}

proof fn lemma_threshold(x: int, p: int, c: int, q: int, r: int)
    requires p >= 1, c == q * p + r, 0 <= r < p,
    ensures sign(x * p - c) == ord_half(x, q, r != 0),
{
    if x <= q - 1 {
        assert(x * p <= (q - 1) * p) by (nonlinear_arith) requires x <= q - 1, p >= 1;
        assert((q - 1) * p == q * p - p) by (nonlinear_arith);
    } else if x == q {
        assert(x * p == q * p);
    } else {
        assert(x * p >= (q + 1) * p) by (nonlinear_arith) requires x >= q + 1, p >= 1;
        assert((q + 1) * p == q * p + p) by (nonlinear_arith);
    }
}

fn floor_div(c: i128, p: i128) -> (r: (i128, i128))
    requires p >= 1,
    ensures c == r.0 * p + r.1, 0 <= r.1 < p,
{
    if p == 1 {
        proof {
            assert(c == c * p + 0) by (nonlinear_arith) requires p == 1;
        }
        return (c, 0);
    }
    let pu = p as u128;
    if c >= 0 {
        let cu = c as u128;
        let q = cu / pu;
        let r = cu % pu;
        proof {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(cu as int, pu as int);
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(cu as int, pu as int);
            vstd::arithmetic::div_mod::lemma_div_pos_is_pos(cu as int, pu as int);
            assert(q <= cu) by (nonlinear_arith) requires cu == pu * q + r, pu >= 1, q >= 0, r >= 0;
            assert(cu as int == q as int * p + r as int) by (nonlinear_arith) requires cu == pu * q + r, pu == p;
        }
        (q as i128, r as i128)
    } else {
        let a: u128 = ((-(c + 1)) as u128) + 1;
        let qa = a / pu;
        let ra = a % pu;
        proof {
            assert(a as int == -c);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a as int, pu as int);
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(a as int, pu as int);
            vstd::arithmetic::div_mod::lemma_div_pos_is_pos(a as int, pu as int);
            assert(2 * qa <= a) by (nonlinear_arith) requires a == pu * qa + ra, pu >= 2, qa >= 0, ra >= 0;
            assert(a as int == qa as int * p + ra as int) by (nonlinear_arith) requires a == pu * qa + ra, pu == p;
        }
        let qi = qa as i128;
        let ri = ra as i128;
        if ri == 0 {
            proof {
                assert(c == (-qi) * p) by (nonlinear_arith) requires -c == qi * p + ri, ri == 0;
            }
            (-qi, 0)
        } else {
            proof {
                assert(c == (-qi - 1) * p + (p - ri)) by (nonlinear_arith) requires -c == qi * p + ri;
            }
            (-qi - 1, p - ri)
        }
    }
}

/// The threshold of the comparison of a decimal `x * 10^-s` with the constant `c * 10^-sc`.
pub fn num_threshold(s: u32, c: i128, sc: u32) -> (r: Option<(i128, bool)>)
    ensures
        r matches Some((q, h)) ==> forall|x: int| #[trigger] num_cmp(x, s as nat, c as int, sc as nat) == ord_half(x, q as int, h),
{
    if sc <= s {
        let p = pow10_exec(s - sc)?;
        let q = c.checked_mul(p)?;
        proof {
            assert(pow10(0) == 1);
            assert forall|x: int| #[trigger] num_cmp(x, s as nat, c as int, sc as nat) == ord_half(x, q as int, false) by {
                assert(max_nat(s as nat, sc as nat) == s as nat);
                assert(align(x, s as nat, s as nat) == x * pow10(0));
                assert(align(c as int, sc as nat, s as nat) == c * p);
            }
        }
        Some((q, false))
    } else {
        let p = pow10_exec(sc - s)?;
        proof {
            crate::spec::numeric::lemma_pow10_positive((sc - s) as nat);
        }
        let (q, r) = floor_div(c, p);
        proof {
            assert(pow10(0) == 1);
            assert forall|x: int| #[trigger] num_cmp(x, s as nat, c as int, sc as nat) == ord_half(x, q as int, r != 0) by {
                assert(max_nat(s as nat, sc as nat) == sc as nat);
                assert(align(x, s as nat, sc as nat) == x * p);
                assert(align(c as int, sc as nat, sc as nat) == c * pow10(0));
                lemma_threshold(x, p as int, c as int, q as int, r as int);
            }
        }
        Some((q, r != 0))
    }
}

/// The value of an integer-family stored integer `x`: `int` (0), `date` (1, days since 1970) or `numeric` at
/// scale `sc` (2).
pub open spec fn fam_val(fam: u8, sc: u32, x: int) -> Val {
    if fam == 0 {
        Val::Int(x)
    } else if fam == 1 {
        Val::Date(x - 10957)
    } else {
        Val::Num { coeff: x, scale: sc as nat }
    }
}

/// An integer-family slice as an integer column with its family and scale.
fn int_col(s: &TCol) -> (r: Option<(NCol, u8, u32)>)
    ensures
        r matches Some((col, fam, sc)) ==> ncol_len(col) == tcol_len(*s) && fam <= 2
            && forall|j: int| #[trigger] tcol_value(*s, j) == fam_val(fam, sc, ncol_val(col, j)),
{
    match s {
        TCol::I32(v) => Some((NCol::I32(*v), 0, 0)),
        TCol::I64(v) => Some((NCol::I64(*v), 0, 0)),
        TCol::N32(v, sc) => Some((NCol::I32(*v), 2, *sc)),
        TCol::N64(v, sc) => Some((NCol::I64(*v), 2, *sc)),
        TCol::N128(v, sc) => Some((NCol::N(*v), 2, *sc)),
        TCol::Date(v) => Some((NCol::I32(*v), 1, 0)),
        _ => None,
    }
}

fn const_threshold(fam: u8, sc: u32, v: SVal) -> (r: Option<(i128, bool)>)
    requires fam <= 2,
    ensures
        r matches Some((q, h)) ==> forall|x: int| #[trigger] compare(fam_val(fam, sc, x), v@) == Some(ord_half(x, q as int, h)),
{
    if fam == 0 {
        match v {
            SVal::Int(c) => Some((c as i128, false)),
            SVal::Num(c, s2) => num_threshold(0, c, s2),
            _ => None,
        }
    } else if fam == 2 {
        match v {
            SVal::Int(c) => num_threshold(sc, c as i128, 0),
            SVal::Num(c, s2) => num_threshold(sc, c, s2),
            _ => None,
        }
    } else {
        match v {
            SVal::Date(d) => {
                proof {
                    assert forall|x: int| #[trigger] compare(fam_val(fam, sc, x), v@) == Some(ord_half(x, d as int + 10957, false)) by {
                        lemma_ord_shift(x, 10957, d as int, false);
                    }
                }
                Some((d as i128 + 10957, false))
            },
            SVal::Ts(t) => {
                let (q, r) = floor_div(t as i128, 86_400_000_000i128);
                if q > 0x7fff_ffff_ffff_ffff {
                    return None;
                }
                proof {
                    assert forall|x: int| #[trigger] compare(fam_val(fam, sc, x), v@) == Some(ord_half(x, q + 10957, r != 0)) by {
                        assert(date_as_usecs(x - 10957) == (x - 10957) * 86_400_000_000);
                        lemma_threshold(x - 10957, 86_400_000_000, t as int, q as int, r as int);
                        lemma_ord_shift(x, 10957, q as int, r != 0);
                    }
                }
                Some((q + 10957, r != 0))
            },
            _ => None,
        }
    }
}

/// A comparison of a dictionary-coded text column with a text constant: one truth per dictionary entry.
fn dict_leaf(op: CmpOp, codes: &'static [u8], offs: &'static [u32], bytes: &'static [u8], cb: &[u8], Ghost(n): Ghost<int>) -> (r: Option<Leaf>)
    requires tcol_wf(TCol::Dict { codes, offs, bytes }, n),
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && !(l is Like)
            && forall|j: int| 0 <= j < n ==> cmp_truth(op, #[trigger] tcol_value(TCol::Dict { codes, offs, bytes }, j), Val::Text(cb@))
                == Ok::<Truth, SqlError>(lv(l, j)),
{
    let nd = offs.len() - 1;
    let _bl = bytes.len();
    let mut tab: Vec<Truth> = Vec::with_capacity(nd);
    let mut d: usize = 0;
    while d < nd
        invariant
            tcol_wf(TCol::Dict { codes, offs, bytes }, n),
            nd == offs@.len() - 1,
            d <= nd,
            tab@.len() == d,
            forall|e: int| 0 <= e < d ==> cmp_truth(op, Val::Text(bytes@.subrange(offs@[e] as int, offs@[e + 1] as int)), Val::Text(cb@))
                == Ok::<Truth, SqlError>(#[trigger] tab@[e]),
        decreases nd - d,
    {
        let lo = offs[d] as usize;
        let hi = offs[d + 1] as usize;
        let ent = vstd::slice::slice_subrange(bytes, lo, hi);
        match cmp_truth_sval(op, SVal::Text(ent), SVal::Text(cb)) {
            Ok(t) => { tab.push(t); },
            Err(_) => { return None; },
        }
        d = d + 1;
    }
    let l = Leaf::Codes { codes, tab };
    proof {
        assert forall|j: int| 0 <= j < n implies cmp_truth(op, #[trigger] tcol_value(TCol::Dict { codes, offs, bytes }, j), Val::Text(cb@))
            == Ok::<Truth, SqlError>(lv(l, j)) by {
            let e = codes@[j] as int;
            assert(e < nd);
        }
    }
    Some(l)
}

/// A comparison of a sorted-dictionary column with a text constant: the constant resolved once against the
/// dictionary (`dictionary_search::dk_cmp_codes`) into a code range; a NULL row is `Unknown`.
fn dk_leaf(op: CmpOp, codes: &Codes, offs: &'static [u64], bytes: &'static [u8], cb: &[u8], Ghost(n): Ghost<int>) -> (r: Leaf)
    requires tcol_wf(TCol::Dk { codes: *codes, offs, bytes }, n),
    ensures
        leaf_wf(r, n as nat) && r is Nk
            && forall|j: int| 0 <= j < n ==> cmp_truth(op, #[trigger] tcol_value(TCol::Dk { codes: *codes, offs, bytes }, j), Val::Text(cb@))
                == Ok::<Truth, SqlError>(lv(r, j)),
{
    proof {
        lemma_dk_wf(*codes, offs@, bytes@, n);
    }
    let ne = offs.len() - 1;
    let (lo, hi, neg) = crate::agent::storage_access::dictionary_search::dk_cmp_codes(op, offs, bytes, cb);
    let l = Leaf::Nk(NLeaf::DkR { codes: codes_copy(codes), lo: lo as u64, hi: hi as u64, neg, nc: ne as u64, nt: Truth::Unknown });
    proof {
        reveal(nlv);
        reveal(nleaf_wf);
        assert forall|j: int| 0 <= j < n implies cmp_truth(op, #[trigger] tcol_value(TCol::Dk { codes: *codes, offs, bytes }, j), Val::Text(cb@))
            == Ok::<Truth, SqlError>(lv(l, j)) by {
            lemma_dk_value(*codes, offs@, bytes@, j);
            let x = codes_at(*codes, j);
            assert(x <= ne);
            if x != ne {
                assert(cmp_holds(op, lex_cmp(dk_entry(offs@, bytes@, x), cb@)) == ((lo <= x && x < hi) != neg));
            }
        }
    }
    l
}

/// A comparison of a nullable integer-family column with a constant: the threshold of the non-NULL slice, and
/// `Unknown` on a NULL row (`None` for a text slice or a constant of another type).
fn nul_leaf(op: CmpOp, sl: &ColumnSlice, valid: &'static [u8], v: SVal, Ghost(n): Ghost<int>) -> (r: Option<Leaf>)
    requires tcol_wf(TCol::Nul(*sl, valid), n),
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && l is Nk
            && forall|j: int| 0 <= j < n ==> cmp_truth(op, #[trigger] tcol_value(TCol::Nul(*sl, valid), j), v@)
                == Ok::<Truth, SqlError>(lv(l, j)),
{
    proof {
        lemma_nul_wf(*sl, valid@, n);
    }
    let inner = tcol_of_slice(slice_copy(sl));
    let (col, fam, sc) = int_col(&inner)?;
    let (q, h) = const_threshold(fam, sc, v)?;
    let l = Leaf::Nk(NLeaf::NulK { op, col, valid, c: q, half: h });
    proof {
        reveal(nlv);
        reveal(nleaf_wf);
        lemma_tcol_len(inner, n);
        assert forall|j: int| 0 <= j < n implies cmp_truth(op, #[trigger] tcol_value(TCol::Nul(*sl, valid), j), v@)
            == Ok::<Truth, SqlError>(lv(l, j)) by {
            lemma_nul_value(*sl, valid@, j);
            if valid@[j] != 0 {
                assert(tcol_value(inner, j) == slice_value(*sl, j));
                assert(tcol_value(inner, j) == fam_val(fam, sc, ncol_val(col, j)));
                assert(compare(fam_val(fam, sc, ncol_val(col, j)), v@) == Some(ord_half(ncol_val(col, j), q as int, h)));
            }
        }
    }
    Some(l)
}

#[verifier::spinoff_prover]
pub fn txt_col(s: &TCol, Ghost(n): Ghost<nat>) -> (r: Option<TxtCol>)
    requires tcol_wf(*s, n as int),
    ensures
        r matches Some(t) ==> txt_wf(t, n)
            && forall|j: int| 0 <= j < n ==> #[trigger] tcol_value(*s, j) == Val::Text(txt_row(t, j)),
{
    match s {
        TCol::T64(o, b) => {
            let _bl = b.len();
            let t = TxtCol::Rel64(*o, *b);
            proof {
                assert forall|j: int| 0 <= j < n implies #[trigger] tcol_value(*s, j) == Val::Text(txt_row(t, j)) by {}
            }
            Some(t)
        },
        TCol::T32(o, b) => {
            let _bl = b.len();
            let t = TxtCol::Abs32(*o, *b);
            proof {
                assert forall|i: int| #![trigger o@[i]] 0 <= i < n implies o@[i] <= o@[i + 1] && o@[i + 1] <= b@.len() by {
                    assert(tcol_wf(*s, n as int));
                }
                assert forall|j: int| 0 <= j < n implies #[trigger] tcol_value(*s, j) == Val::Text(txt_row(t, j)) by {}
            }
            Some(t)
        },
        TCol::T64Z(o, b) => {
            let _bl = b.len();
            let t = TxtCol::Abs64(*o, *b);
            proof {
                assert forall|j: int| 0 <= j < n implies #[trigger] tcol_value(*s, j) == Val::Text(txt_row(t, j)) by {}
            }
            Some(t)
        },
        _ => None,
    }
}

fn leaf_const(op: CmpOp, s: &TCol, v: SVal, n: usize) -> (r: Option<Leaf>)
    requires tcol_wf(*s, n as int), tcol_len(*s) == n,
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && !(l is Like)
            && forall|j: int| 0 <= j < n ==> cmp_truth(op, #[trigger] tcol_value(*s, j), v@) == Ok::<Truth, SqlError>(lv(l, j)),
{
    match v {
        SVal::Null => {
            return Some(Leaf::Const(Truth::Unknown));
        },
        _ => {},
    }
    match s {
        TCol::Dict { codes, offs, bytes } => {
            match v {
                SVal::Text(cb) => {
                    let l = dict_leaf(op, codes, offs, bytes, cb, Ghost(n as int));
                    return l;
                },
                _ => {
                    return None;
                },
            }
        },
        TCol::Dk { codes, offs, bytes } => {
            match v {
                SVal::Text(cb) => {
                    let l = dk_leaf(op, codes, offs, bytes, cb, Ghost(n as int));
                    return Some(l);
                },
                _ => {
                    return None;
                },
            }
        },
        TCol::Nul(sl, valid) => {
            return nul_leaf(op, sl, valid, v, Ghost(n as int));
        },
        _ => {},
    }
    match txt_col(s, Ghost(n as nat)) {
        Some(tc) => {
            match v {
                SVal::Text(cb) => {
                    let c = bytes_vec(cb);
                    let l = Leaf::TextK { op, txt: tc, lit: c };
                    proof {
                        assert forall|j: int| 0 <= j < n implies cmp_truth(op, #[trigger] tcol_value(*s, j), v@) == Ok::<Truth, SqlError>(lv(l, j)) by {
                            assert(tcol_value(*s, j) == Val::Text(txt_row(tc, j)));
                        }
                    }
                    return Some(l);
                },
                _ => {
                    return None;
                },
            }
        },
        None => {},
    }
    let (col, fam, sc) = int_col(s)?;
    let (q, h) = const_threshold(fam, sc, v)?;
    let l = Leaf::IntK { op, col, c: q, half: h };
    proof {
        assert forall|j: int| 0 <= j < n implies cmp_truth(op, #[trigger] tcol_value(*s, j), v@) == Ok::<Truth, SqlError>(lv(l, j)) by {
            assert(tcol_value(*s, j) == fam_val(fam, sc, ncol_val(col, j)));
            assert(compare(fam_val(fam, sc, ncol_val(col, j)), v@) == Some(ord_half(ncol_val(col, j), q as int, h)));
        }
    }
    Some(l)
}

/// A comparison of two integer-family columns of one input (same family; numeric at one scale).
fn leaf_cols(op: CmpOp, sa: &TCol, sb: &TCol, n: usize) -> (r: Option<Leaf>)
    requires tcol_len(*sa) == n, tcol_len(*sb) == n,
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && !(l is Like)
            && forall|j: int| 0 <= j < n ==> cmp_truth(op, #[trigger] tcol_value(*sa, j), tcol_value(*sb, j)) == Ok::<Truth, SqlError>(lv(l, j)),
{
    let (ca, fa, sca) = int_col(sa)?;
    let (cb, fb, scb) = int_col(sb)?;
    if fa != fb || sca != scb {
        return None;
    }
    let l = Leaf::IntCC { op, x: ca, y: cb };
    proof {
        assert(pow10(0) == 1);
        assert forall|j: int| 0 <= j < n implies cmp_truth(op, #[trigger] tcol_value(*sa, j), tcol_value(*sb, j)) == Ok::<Truth, SqlError>(lv(l, j)) by {
            let x = ncol_val(ca, j);
            let y = ncol_val(cb, j);
            assert(tcol_value(*sa, j) == fam_val(fa, sca, x));
            assert(tcol_value(*sb, j) == fam_val(fb, scb, y));
            if fa == 2 {
                assert(max_nat(sca as nat, sca as nat) == sca as nat);
                assert(align(x, sca as nat, sca as nat) == x * pow10(0));
                assert(align(y, sca as nat, sca as nat) == y * pow10(0));
            }
        }
    }
    Some(l)
}

fn flip(op: CmpOp) -> (r: CmpOp)
    ensures forall|c: int| #[trigger] cmp_holds(op, c) == cmp_holds(r, -c),
{
    match op {
        CmpOp::Eq => CmpOp::Eq,
        CmpOp::Ne => CmpOp::Ne,
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
    }
}

proof fn lemma_compare_flip(a: Val, b: Val)
    ensures
        compare(b, a) == match compare(a, b) {
            Some(c) => Some(-c),
            None => None::<int>,
        },
{
    match (a, b) {
        (Val::Text(x), Val::Text(y)) => {
            crate::bridge::order::lemma_lex_cmp_antisym(x, y);
        },
        _ => {},
    }
}

proof fn lemma_cmp_truth_flip(op: CmpOp, fop: CmpOp, a: Val, b: Val)
    requires forall|c: int| #[trigger] cmp_holds(op, c) == cmp_holds(fop, -c),
    ensures cmp_truth(op, a, b) == cmp_truth(fop, b, a),
{
    lemma_compare_flip(a, b);
    if !(a is Null) && !(b is Null) {
        match compare(a, b) {
            Some(c) => {
                assert(cmp_holds(op, c) == cmp_holds(fop, -c));
            },
            None => {},
        }
    }
}

/// `Cmp { op, a, b }`: a `SUBSTRING` of a column of input `k` against a text constant (either side), or a column
/// against a constant or another column of `k`.
#[verifier::spinoff_prover]
fn cmp_leaf<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, op: CmpOp, a: &'a EExpr, b: &'a EExpr,
    Ghost(db): Ghost<Database>) -> (r: Option<Leaf>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && !(l is Like) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, Pred::Cmp { op, a: view_expr(*a), b: view_expr(*b) }, id)
                == Ok::<Truth, SqlError>(lv(l, id as int)),
{
    if is_sub(a) {
        let l = sub_leaf(env, k, t, n, op, a, b, false, Ghost(db))?;
        proof {
            assert forall|id: u32| (id as int) < n implies
                #[trigger] pred_at(db, env, k as int, Pred::Cmp { op, a: view_expr(*a), b: view_expr(*b) }, id)
                    == Ok::<Truth, SqlError>(lv(l, id as int)) by {
                assert(pred_at(db, env, k as int, sub_cmp(false, op, *a, *b), id) == Ok::<Truth, SqlError>(lv(l, id as int)));
            }
        }
        return Some(l);
    }
    if is_sub(b) {
        let l = sub_leaf(env, k, t, n, op, b, a, true, Ghost(db))?;
        proof {
            assert forall|id: u32| (id as int) < n implies
                #[trigger] pred_at(db, env, k as int, Pred::Cmp { op, a: view_expr(*a), b: view_expr(*b) }, id)
                    == Ok::<Truth, SqlError>(lv(l, id as int)) by {
                assert(pred_at(db, env, k as int, sub_cmp(true, op, *b, *a), id) == Ok::<Truth, SqlError>(lv(l, id as int)));
            }
        }
        return Some(l);
    }
    cmp_leaf_cols(env, k, t, n, op, a, b, Ghost(db))
}

/// `Cmp { op, a, b }` with a column of input `k` on one side and a constant or another column of `k` on the other.
fn cmp_leaf_cols<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, op: CmpOp, a: &'a EExpr, b: &'a EExpr,
    Ghost(db): Ghost<Database>) -> (r: Option<Leaf>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && !(l is Like) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, Pred::Cmp { op, a: view_expr(*a), b: view_expr(*b) }, id)
                == Ok::<Truth, SqlError>(lv(l, id as int)),
{
    match col_of(env, k, a) {
        Some((ia, ca)) => {
            match col_of(env, k, b) {
                Some((ib, cb)) => cmp_cc(env, k, t, n, op, a, b, ia, ca, ib, cb, Ghost(db)),
                None => cmp_ck(env, k, t, n, op, a, b, ia, ca, Ghost(db)),
            }
        },
        None => {
            let (ib, cb) = col_of(env, k, b)?;
            cmp_kc(env, k, t, n, op, a, b, ib, cb, Ghost(db))
        },
    }
}

/// `Cmp` of the column `x` (position `i`, column `c` of input `k`, base table `t`) with the column `y` (`other`:
/// its position and column) or the constant `y` (value `v`), on the single tuple of row `id` (`flipped`: the
/// constant is the left operand).
#[verifier::spinoff_prover]
proof fn lemma_cmp_at<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, t: int, op: CmpOp, x: EExpr, y: EExpr, i: usize,
    c: usize, other: Option<(usize, usize)>, v: Val, flipped: bool, id: u32)
    requires
        env_ok(env, db),
        0 <= k < env.inputs@.len(),
        k <= usize::MAX,
        env.inputs@[k] is Base,
        env.inputs@[k]->Base_0 == t,
        (id as int) < db.tables[t].len(),
        x == EExpr::Col(i) && env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len()
            && env.posmap@[i - env.ctx@.len()] == (k as usize, c),
        other matches Some((i2, c2)) ==> !flipped && y == EExpr::Col(i2) && env.ctx@.len() <= i2 < env.ctx@.len() + env.posmap@.len()
            && env.posmap@[i2 - env.ctx@.len()] == (k as usize, c2),
        other is None ==> forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==>
            #[trigger] eval_expr(db, env_row(db, env, tup), view_expr(y)) == Ok::<Val, SqlError>(v),
    ensures
        other matches Some((i2, c2)) ==>
            pred_at(db, env, k, Pred::Cmp { op, a: view_expr(x), b: view_expr(y) }, id)
                == cmp_truth(op, tcol_value(env.tabs.cols@[t][c as int], id as int), tcol_value(env.tabs.cols@[t][c2 as int], id as int)),
        other is None && !flipped ==>
            pred_at(db, env, k, Pred::Cmp { op, a: view_expr(x), b: view_expr(y) }, id)
                == cmp_truth(op, tcol_value(env.tabs.cols@[t][c as int], id as int), v),
        other is None && flipped ==>
            pred_at(db, env, k, Pred::Cmp { op, a: view_expr(y), b: view_expr(x) }, id)
                == cmp_truth(op, v, tcol_value(env.tabs.cols@[t][c as int], id as int)),
{
    lemma_col_cell(db, env, k, t, i as int, c as int, id);
    assert(view_expr(x) == Expr::Col(i as nat));
    match other {
        Some((i2, c2)) => {
            lemma_col_cell(db, env, k, t, i2 as int, c2 as int, id);
            assert(view_expr(y) == Expr::Col(i2 as nat));
        },
        None => {
            assert(input_wf(db, &env.inputs@[k]));
            lemma_single_ok(db, env, k, id);
            let row = env_row(db, env, single_tuple(env.inputs@.len() as nat, k, id));
            assert(eval_expr(db, row, view_expr(y)) == Ok::<Val, SqlError>(v));
        },
    }
}

/// `Cmp { op, a, b }` with columns `a` (position `ia`, column `ca`) and `b` (`ib`, `cb`) of input `k`.
#[verifier::spinoff_prover]
fn cmp_cc<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, op: CmpOp, a: &'a EExpr, b: &'a EExpr,
    ia: usize, ca: usize, ib: usize, cb: usize, Ghost(db): Ghost<Database>) -> (r: Option<Leaf>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
        *a == EExpr::Col(ia) && env.ctx@.len() <= ia < env.ctx@.len() + env.posmap@.len()
            && env.posmap@[ia - env.ctx@.len()] == (k, ca),
        *b == EExpr::Col(ib) && env.ctx@.len() <= ib < env.ctx@.len() + env.posmap@.len()
            && env.posmap@[ib - env.ctx@.len()] == (k, cb),
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && !(l is Like) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, Pred::Cmp { op, a: view_expr(*a), b: view_expr(*b) }, id)
                == Ok::<Truth, SqlError>(lv(l, id as int)),
{
    proof {
        lemma_col_cell(db, env, k as int, t as int, ia as int, ca as int, 0);
        lemma_col_cell(db, env, k as int, t as int, ib as int, cb as int, 0);
        lemma_table_cell(env.tabs, db, t as int, ca as int, 0);
        lemma_table_cell(env.tabs, db, t as int, cb as int, 0);
    }
    let sa = &env.tabs.cols[t][ca];
    let sb = &env.tabs.cols[t][cb];
    let l = leaf_cols(op, sa, sb, n)?;
    proof {
        assert forall|id: u32| (id as int) < n implies
            #[trigger] pred_at(db, env, k as int, Pred::Cmp { op, a: view_expr(*a), b: view_expr(*b) }, id)
                == Ok::<Truth, SqlError>(lv(l, id as int)) by {
            lemma_cmp_at(db, env, k as int, t as int, op, *a, *b, ia, ca, Some((ib, cb)), Val::Null, false, id);
        }
    }
    Some(l)
}

/// `Cmp { op, a, b }` with the column `a` (position `ia`, column `ca`) of input `k` and a constant `b`.
#[verifier::spinoff_prover]
fn cmp_ck<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, op: CmpOp, a: &'a EExpr, b: &'a EExpr,
    ia: usize, ca: usize, Ghost(db): Ghost<Database>) -> (r: Option<Leaf>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
        *a == EExpr::Col(ia) && env.ctx@.len() <= ia < env.ctx@.len() + env.posmap@.len()
            && env.posmap@[ia - env.ctx@.len()] == (k, ca),
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && !(l is Like) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, Pred::Cmp { op, a: view_expr(*a), b: view_expr(*b) }, id)
                == Ok::<Truth, SqlError>(lv(l, id as int)),
{
    proof {
        lemma_col_cell(db, env, k as int, t as int, ia as int, ca as int, 0);
        lemma_table_cell(env.tabs, db, t as int, ca as int, 0);
    }
    let sa = &env.tabs.cols[t][ca];
    let v = const_val(env, b, Ghost(db))?;
    let l = leaf_const(op, sa, v, n)?;
    proof {
        assert forall|id: u32| (id as int) < n implies
            #[trigger] pred_at(db, env, k as int, Pred::Cmp { op, a: view_expr(*a), b: view_expr(*b) }, id)
                == Ok::<Truth, SqlError>(lv(l, id as int)) by {
            lemma_cmp_at(db, env, k as int, t as int, op, *a, *b, ia, ca, None, v@, false, id);
        }
    }
    Some(l)
}

/// `Cmp { op, a, b }` with a constant `a` and the column `b` (position `ib`, column `cb`) of input `k`.
#[verifier::spinoff_prover]
fn cmp_kc<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, op: CmpOp, a: &'a EExpr, b: &'a EExpr,
    ib: usize, cb: usize, Ghost(db): Ghost<Database>) -> (r: Option<Leaf>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
        *b == EExpr::Col(ib) && env.ctx@.len() <= ib < env.ctx@.len() + env.posmap@.len()
            && env.posmap@[ib - env.ctx@.len()] == (k, cb),
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && !(l is Like) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, Pred::Cmp { op, a: view_expr(*a), b: view_expr(*b) }, id)
                == Ok::<Truth, SqlError>(lv(l, id as int)),
{
    proof {
        lemma_col_cell(db, env, k as int, t as int, ib as int, cb as int, 0);
        lemma_table_cell(env.tabs, db, t as int, cb as int, 0);
    }
    let sb = &env.tabs.cols[t][cb];
    let v = const_val(env, a, Ghost(db))?;
    let fop = flip(op);
    let l = leaf_const(fop, sb, v, n)?;
    proof {
        assert forall|id: u32| (id as int) < n implies
            #[trigger] pred_at(db, env, k as int, Pred::Cmp { op, a: view_expr(*a), b: view_expr(*b) }, id)
                == Ok::<Truth, SqlError>(lv(l, id as int)) by {
            lemma_cmp_at(db, env, k as int, t as int, op, *b, *a, ib, cb, None, v@, true, id);
            lemma_cmp_truth_flip(op, fop, v@, tcol_value(env.tabs.cols@[t as int][cb as int], id as int));
        }
    }
    Some(l)
}

#[verifier::spinoff_prover]
proof fn lemma_like_pred<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, t: int, i: usize, c: int, args: Seq<EExpr>,
    pv: Val, ev: Val, id: u32)
    requires
        env_ok(env, db),
        0 <= k < env.inputs@.len(),
        env.inputs@[k] is Base,
        env.inputs@[k]->Base_0 == t,
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k as usize, c as usize),
        0 <= c <= usize::MAX,
        0 <= k <= usize::MAX,
        (id as int) < db.tables[t].len(),
        args.len() == 3,
        args[0] == EExpr::Col(i),
        forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==>
            #[trigger] eval_expr(db, env_row(db, env, tup), view_expr(args[1])) == Ok::<Val, SqlError>(pv),
        forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==>
            #[trigger] eval_expr(db, env_row(db, env, tup), view_expr(args[2])) == Ok::<Val, SqlError>(ev),
    ensures
        pred_at(db, env, k, Pred::OfBool(Expr::Call { f: ScalarFn::Like, args: view_exprs(args) }), id)
            == truth_res(like_value(tcol_value(env.tabs.cols@[t][c], id as int), pv, ev)),
{
    let tup = single_tuple(env.inputs@.len() as nat, k, id);
    let row = env_row(db, env, tup);
    lemma_col_cell(db, env, k, t, i as int, c, id);
    assert(input_wf(db, &env.inputs@[k]));
    lemma_single_ok(db, env, k, id);
    assert(view_expr(args[0]) == Expr::Col(i as nat));
    assert(eval_expr(db, row, view_expr(args[1])) == Ok::<Val, SqlError>(pv));
    assert(eval_expr(db, row, view_expr(args[2])) == Ok::<Val, SqlError>(ev));
    lemma_like_eval_row(db, row, args, tcol_value(env.tabs.cols@[t][c], id as int), pv, ev);
}

/// The checked pattern of `LIKE` with pattern `pv` and escape `ev` (`Some(None)`: a null pattern or escape, the
/// outcome is null on every value; `None`: outside the fast path).
fn like_pat<'a>(pv: SVal<'a>, ev: SVal<'a>) -> (r: Option<Option<LikePattern>>)
    ensures
        r matches Some(Some(lp)) ==> like_pattern_wf(lp) && forall|x: Seq<u8>|
            #[trigger] like_value(Val::Text(x), pv@, ev@) == Ok::<Val, SqlError>(Val::Bool(like_truth(lp, x))),
        r matches Some(None) ==> forall|v: Val| #[trigger] like_value(v, pv@, ev@) == Ok::<Val, SqlError>(Val::Null),
{
    match pv {
        SVal::Text(pb) => match ev {
            SVal::Text(eb) => {
                let lp = like_compile(pb, eb)?;
                Some(Some(lp))
            },
            SVal::Null => Some(None),
            _ => None,
        },
        SVal::Null => Some(None),
        _ => None,
    }
}

/// LIKE of a dictionary-coded text column against a checked pattern: one truth per dictionary entry, matched once
/// on the calling thread (`None`: an entry outside the ASCII fast path).
fn dict_like(lp: &LikePattern, codes: &'static [u8], offs: &'static [u32], bytes: &'static [u8], Ghost(n): Ghost<int>) -> (r: Option<Leaf>)
    requires tcol_wf(TCol::Dict { codes, offs, bytes }, n), like_pattern_wf(*lp),
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && !(l is Like)
            && forall|j: int| 0 <= j < n ==> (#[trigger] tcol_value(TCol::Dict { codes, offs, bytes }, j)) is Text
                && lv(l, j) == truth_of(like_truth(*lp, tcol_value(TCol::Dict { codes, offs, bytes }, j)->Text_0)),
{
    let nd = offs.len() - 1;
    let _bl = bytes.len();
    let mut tab: Vec<Truth> = Vec::with_capacity(nd);
    let mut d: usize = 0;
    while d < nd
        invariant
            tcol_wf(TCol::Dict { codes, offs, bytes }, n),
            like_pattern_wf(*lp),
            nd == offs@.len() - 1,
            bytes@.len() <= usize::MAX,
            d <= nd,
            tab@.len() == d,
            forall|e: int| 0 <= e < d ==> #[trigger] tab@[e]
                == truth_of(like_truth(*lp, bytes@.subrange(offs@[e] as int, offs@[e + 1] as int))),
        decreases nd - d,
    {
        proof {
            assert(offs@[d as int] <= offs@[d + 1]);
            assert(offs@[d + 1] <= bytes@.len());
        }
        let lo = offs[d] as usize;
        let hi = offs[d + 1] as usize;
        let m = like_range(lp, bytes, lo, hi)?;
        tab.push(tr(m));
        d = d + 1;
    }
    let l = Leaf::Codes { codes, tab };
    proof {
        assert forall|j: int| 0 <= j < n implies (#[trigger] tcol_value(TCol::Dict { codes, offs, bytes }, j)) is Text
            && lv(l, j) == truth_of(like_truth(*lp, tcol_value(TCol::Dict { codes, offs, bytes }, j)->Text_0)) by {
            let e = codes@[j] as int;
            assert(e < nd);
        }
    }
    Some(l)
}

/// LIKE of a sorted-dictionary column against a checked pattern: one truth per entry, matched once on the calling
/// thread (an entry outside the ASCII fast path by the general evaluator `like_value_exec`); the NULL code is
/// `Unknown` (`None`: the general evaluator failed, or the pattern or escape is not text).
fn dk_like<'a>(lp: &LikePattern, pv: SVal<'a>, ev: SVal<'a>, codes: &Codes, offs: &'static [u64], bytes: &'static [u8],
    Ghost(n): Ghost<int>) -> (r: Option<Leaf>)
    requires
        tcol_wf(TCol::Dk { codes: *codes, offs, bytes }, n),
        like_pattern_wf(*lp),
        forall|x: Seq<u8>| #[trigger] like_value(Val::Text(x), pv@, ev@) == Ok::<Val, SqlError>(Val::Bool(like_truth(*lp, x))),
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && l is Nk
            && forall|j: int| 0 <= j < n ==> truth_res(like_value(#[trigger] tcol_value(TCol::Dk { codes: *codes, offs, bytes }, j), pv@, ev@))
                == Ok::<Truth, SqlError>(lv(l, j)),
{
    proof {
        lemma_dk_wf(*codes, offs@, bytes@, n);
    }
    let _bl = bytes.len();
    let ne = offs.len() - 1;
    let pvec = match pv {
        SVal::Text(pb) => bytes_vec(pb),
        _ => {
            return None;
        },
    };
    let evec = match ev {
        SVal::Text(eb) => bytes_vec(eb),
        _ => {
            return None;
        },
    };
    let pe = crate::exec::value::EVal::Text(pvec);
    let ee = crate::exec::value::EVal::Text(evec);
    proof {
        assert(pe@ == pv@);
        assert(ee@ == ev@);
    }
    let mut tab: Vec<Truth> = Vec::with_capacity(ne + 1);
    let mut d: usize = 0;
    while d < ne
        invariant
            dk_dict_wf(offs@, bytes@),
            like_pattern_wf(*lp),
            ne == offs@.len() - 1,
            bytes@.len() <= usize::MAX,
            pe@ == pv@,
            ee@ == ev@,
            forall|x: Seq<u8>| #[trigger] like_value(Val::Text(x), pv@, ev@) == Ok::<Val, SqlError>(Val::Bool(like_truth(*lp, x))),
            d <= ne,
            tab@.len() == d,
            forall|e: int| 0 <= e < d ==> #[trigger] tab@[e] == truth_of(like_truth(*lp, dk_entry(offs@, bytes@, e))),
        decreases ne - d,
    {
        proof {
            assert(offs@[d as int] <= offs@[d + 1] <= bytes@.len());
        }
        let lo = offs[d] as usize;
        let hi = offs[d + 1] as usize;
        let t = match like_range(lp, bytes, lo, hi) {
            Some(m) => tr(m),
            None => {
                let ent = bytes_vec(slice_subrange(bytes, lo, hi));
                let ghost eg = ent@;
                let r = crate::exec::fns::like::like_value_exec(&crate::exec::value::EVal::Text(ent), &pe, &ee);
                proof {
                    assert(like_value(Val::Text(eg), pv@, ev@) == Ok::<Val, SqlError>(Val::Bool(like_truth(*lp, eg))));
                }
                match r {
                    Ok(crate::exec::value::EVal::Bool(b)) => tr(b),
                    _ => {
                        return None;
                    },
                }
            },
        };
        tab.push(t);
        d = d + 1;
    }
    tab.push(Truth::Unknown);
    let l = Leaf::Nk(NLeaf::DkTab { codes: codes_copy(codes), tab });
    proof {
        reveal(nlv);
        reveal(nleaf_wf);
        let e0 = Seq::<u8>::empty();
        assert(like_value(Val::Text(e0), pv@, ev@) == Ok::<Val, SqlError>(Val::Bool(like_truth(*lp, e0))));
        assert(like_value(Val::Null, pv@, ev@) == Ok::<Val, SqlError>(Val::Null));
        assert forall|j: int| 0 <= j < n implies truth_res(like_value(#[trigger] tcol_value(TCol::Dk { codes: *codes, offs, bytes }, j), pv@, ev@))
            == Ok::<Truth, SqlError>(lv(l, j)) by {
            lemma_dk_value(*codes, offs@, bytes@, j);
            let x = codes_at(*codes, j);
            assert(x <= ne);
            if x != ne {
                let te = dk_entry(offs@, bytes@, x);
                assert(like_value(Val::Text(te), pv@, ev@) == Ok::<Val, SqlError>(Val::Bool(like_truth(*lp, te))));
            }
        }
    }
    Some(l)
}

/// `OfBool(LIKE(column of input k, constant pattern, constant escape))` on a text column of any layout.
fn like_leaf<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, e: &'a EExpr, Ghost(db): Ghost<Database>) -> (r: Option<Leaf>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, Pred::OfBool(view_expr(*e)), id) == Ok::<Truth, SqlError>(lv(l, id as int)),
{
    match e {
        EExpr::Call { f, args } => {
            match f {
                ScalarFn::Like => {},
                _ => {
                    return None;
                },
            }
            if args.len() != 3 {
                return None;
            }
            let (i, c) = col_of(env, k, &args[0])?;
            proof {
                lemma_col_cell(db, env, k as int, t as int, i as int, c as int, 0);
                lemma_table_cell(env.tabs, db, t as int, c as int, 0);
            }
            let pv = const_val(env, &args[1], Ghost(db))?;
            let ev = const_val(env, &args[2], Ghost(db))?;
            let s = &env.tabs.cols[t][c];
            proof {
                assert forall|id: u32| (id as int) < n implies
                    #[trigger] pred_at(db, env, k as int, Pred::OfBool(view_expr(*e)), id)
                        == truth_res(like_value(tcol_value(*s, id as int), pv@, ev@)) by {
                    lemma_like_pred(db, env, k as int, t as int, i, c as int, args@, pv@, ev@, id);
                }
            }
            let lp = match like_pat(pv, ev)? {
                Some(lp) => lp,
                None => {
                    let l = Leaf::Const(Truth::Unknown);
                    proof {
                        assert forall|id: u32| (id as int) < n implies
                            truth_res(like_value(tcol_value(*s, id as int), pv@, ev@)) == Ok::<Truth, SqlError>(lv(l, id as int)) by {
                            assert(like_value(tcol_value(*s, id as int), pv@, ev@) == Ok::<Val, SqlError>(Val::Null));
                        }
                    }
                    return Some(l);
                },
            };
            let ghost lpg = lp;
            let l = match s {
                TCol::Dk { codes, offs, bytes } => {
                    let l = dk_like(&lp, pv, ev, codes, offs, bytes, Ghost(n as int))?;
                    proof {
                        assert forall|id: u32| (id as int) < n implies
                            truth_res(like_value(tcol_value(*s, id as int), pv@, ev@)) == Ok::<Truth, SqlError>(lv(l, id as int)) by {
                            assert(truth_res(like_value(tcol_value(TCol::Dk { codes: *codes, offs: *offs, bytes: *bytes }, id as int), pv@, ev@))
                                == Ok::<Truth, SqlError>(lv(l, id as int)));
                        }
                    }
                    l
                },
                TCol::Dict { codes, offs, bytes } => {
                    let l = dict_like(&lp, codes, offs, bytes, Ghost(n as int))?;
                    proof {
                        assert forall|id: u32| (id as int) < n implies
                            truth_res(like_value(tcol_value(*s, id as int), pv@, ev@)) == Ok::<Truth, SqlError>(lv(l, id as int)) by {
                            let x = tcol_value(*s, id as int)->Text_0;
                            assert(tcol_value(*s, id as int) == Val::Text(x));
                            assert(like_value(Val::Text(x), pv@, ev@) == Ok::<Val, SqlError>(Val::Bool(like_truth(lpg, x))));
                        }
                    }
                    l
                },
                _ => {
                    let tc = txt_col(s, Ghost(n as nat))?;
                    let pre = prefix_len(&lp);
                    let l = Leaf::Like { txt: tc, lp, pre };
                    proof {
                        assert forall|id: u32| (id as int) < n implies
                            truth_res(like_value(tcol_value(*s, id as int), pv@, ev@)) == Ok::<Truth, SqlError>(lv(l, id as int)) by {
                            let x = txt_row(tc, id as int);
                            assert(tcol_value(*s, id as int) == Val::Text(x));
                            assert(like_value(Val::Text(x), pv@, ev@) == Ok::<Val, SqlError>(Val::Bool(like_truth(lpg, x))));
                        }
                    }
                    l
                },
            };
            Some(l)
        },
        _ => None,
    }
}

// ------------------------------------------------------------------------------------------- SUBSTRING comparisons

#[verifier::spinoff_prover]
proof fn lemma_sub_call<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, t: int, i: usize, c: int, f: ScalarFn, three: bool,
    args: Seq<EExpr>, start: int, len: int, id: u32)
    requires
        env_ok(env, db),
        0 <= k < env.inputs@.len(),
        env.inputs@[k] is Base,
        env.inputs@[k]->Base_0 == t,
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k as usize, c as usize),
        0 <= c <= usize::MAX,
        0 <= k <= usize::MAX,
        (id as int) < db.tables[t].len(),
        three ==> f is Substring3,
        !three ==> f is Substring2,
        args.len() == if three { 3int } else { 2int },
        args[0] == EExpr::Col(i),
        tcol_value(env.tabs.cols@[t][c], id as int) is Text,
        forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==>
            #[trigger] eval_expr(db, env_row(db, env, tup), view_expr(args[1])) == Ok::<Val, SqlError>(Val::Int(start)),
        three ==> len >= 0 && forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==>
            #[trigger] eval_expr(db, env_row(db, env, tup), view_expr(args[2])) == Ok::<Val, SqlError>(Val::Int(len)),
    ensures
        eval_expr(db, env_row(db, env, single_tuple(env.inputs@.len() as nat, k, id)), Expr::Call { f, args: view_exprs(args) })
            == Ok::<Val, SqlError>(Val::Text(char_range(chars(tcol_value(env.tabs.cols@[t][c], id as int)->Text_0), start,
                sub_end(three, start, len)))),
{
    let tup = single_tuple(env.inputs@.len() as nat, k, id);
    let row = env_row(db, env, tup);
    lemma_col_cell(db, env, k, t, i as int, c, id);
    assert(input_wf(db, &env.inputs@[k]));
    lemma_single_ok(db, env, k, id);
    assert(view_expr(args[0]) == Expr::Col(i as nat));
    let x = tcol_value(env.tabs.cols@[t][c], id as int)->Text_0;
    assert(eval_expr(db, row, view_expr(args[0])) == Ok::<Val, SqlError>(Val::Text(x)));
    assert(eval_expr(db, row, view_expr(args[1])) == Ok::<Val, SqlError>(Val::Int(start)));
    if three {
        assert(eval_expr(db, row, view_expr(args[2])) == Ok::<Val, SqlError>(Val::Int(len)));
    }
    lemma_sub_eval(db, row, f, three, args, x, start, len);
}

/// A `SUBSTRING` comparison on a dictionary-coded text column: one truth per dictionary entry (`None`: an entry
/// that is not ASCII).
fn dict_sub(op: CmpOp, start: i128, end: Option<i128>, lit: &Vec<u8>, codes: &'static [u8], offs: &'static [u32],
    bytes: &'static [u8], Ghost(n): Ghost<int>) -> (r: Option<Leaf>)
    requires tcol_wf(TCol::Dict { codes, offs, bytes }, n), pos_ok(start), end matches Some(x) ==> pos_ok(x),
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && !(l is Like) && l is Codes
            && forall|j: int| 0 <= j < n ==> (#[trigger] tcol_value(TCol::Dict { codes, offs, bytes }, j)) is Text
                && lv(l, j) == truth_of(cmp_holds(op, lex_cmp(sub_text(tcol_value(TCol::Dict { codes, offs, bytes }, j)->Text_0,
                    start, end), lit@))),
{
    let nd = offs.len() - 1;
    let _bl = bytes.len();
    let mut tab: Vec<Truth> = Vec::with_capacity(nd);
    let mut d: usize = 0;
    while d < nd
        invariant
            tcol_wf(TCol::Dict { codes, offs, bytes }, n),
            pos_ok(start),
            end matches Some(x) ==> pos_ok(x),
            nd == offs@.len() - 1,
            bytes@.len() <= usize::MAX,
            d <= nd,
            tab@.len() == d,
            forall|e: int| 0 <= e < d ==> #[trigger] tab@[e]
                == truth_of(cmp_holds(op, lex_cmp(sub_text(bytes@.subrange(offs@[e] as int, offs@[e + 1] as int), start, end), lit@))),
        decreases nd - d,
    {
        proof {
            assert(offs@[d as int] <= offs@[d + 1]);
            assert(offs@[d + 1] <= bytes@.len());
        }
        let lo = offs[d] as usize;
        let hi = offs[d + 1] as usize;
        let m = sub_cmp_range(bytes, lo, hi, op, start, end, lit)?;
        tab.push(tr(m));
        d = d + 1;
    }
    let l = Leaf::Codes { codes, tab };
    proof {
        assert forall|j: int| 0 <= j < n implies (#[trigger] tcol_value(TCol::Dict { codes, offs, bytes }, j)) is Text
            && lv(l, j) == truth_of(cmp_holds(op, lex_cmp(sub_text(tcol_value(TCol::Dict { codes, offs, bytes }, j)->Text_0,
                start, end), lit@))) by {
            let e = codes@[j] as int;
            assert(e < nd);
        }
    }
    Some(l)
}

/// The comparison `s op o` (`flipped`: `o op s`).
pub open spec fn sub_cmp(flipped: bool, op: CmpOp, s: EExpr, o: EExpr) -> Pred {
    if flipped {
        Pred::Cmp { op, a: view_expr(o), b: view_expr(s) }
    } else {
        Pred::Cmp { op, a: view_expr(s), b: view_expr(o) }
    }
}

fn is_sub(e: &EExpr) -> (r: bool) {
    match e {
        EExpr::Call { f, .. } => match f {
            ScalarFn::Substring2 | ScalarFn::Substring3 => true,
            _ => false,
        },
        _ => false,
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sub_row_pred<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, t: int, i: usize, c: int, f: ScalarFn, three: bool,
    args: Seq<EExpr>, st: int, ln: int, op: CmpOp, eop: CmpOp, flipped: bool, s: EExpr, o: EExpr, start: i128,
    end: Option<i128>, lit: Seq<u8>, l: Leaf, id: u32)
    requires
        env_ok(env, db),
        0 <= k < env.inputs@.len(),
        env.inputs@[k] is Base,
        env.inputs@[k]->Base_0 == t,
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k as usize, c as usize),
        0 <= c <= usize::MAX,
        0 <= k <= usize::MAX,
        (id as int) < db.tables[t].len(),
        three ==> f is Substring3,
        !three ==> f is Substring2,
        args.len() == if three { 3int } else { 2int },
        args[0] == EExpr::Col(i),
        view_expr(s) == (Expr::Call { f, args: view_exprs(args) }),
        forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==>
            #[trigger] eval_expr(db, env_row(db, env, tup), view_expr(args[1])) == Ok::<Val, SqlError>(Val::Int(st)),
        three ==> ln >= 0 && forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==>
            #[trigger] eval_expr(db, env_row(db, env, tup), view_expr(args[2])) == Ok::<Val, SqlError>(Val::Int(ln)),
        forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==>
            #[trigger] eval_expr(db, env_row(db, env, tup), view_expr(o)) == Ok::<Val, SqlError>(Val::Text(lit)),
        start as int == st,
        oend(end) == sub_end(three, st, ln),
        flipped ==> forall|x: int| #[trigger] cmp_holds(op, x) == cmp_holds(eop, -x),
        !flipped ==> eop == op,
        tcol_value(env.tabs.cols@[t][c], id as int) is Text,
        lv(l, id as int) == truth_of(cmp_holds(eop, lex_cmp(sub_text(tcol_value(env.tabs.cols@[t][c], id as int)->Text_0,
            start, end), lit))),
    ensures
        pred_at(db, env, k, sub_cmp(flipped, op, s, o), id) == Ok::<Truth, SqlError>(lv(l, id as int)),
{
    let x = tcol_value(env.tabs.cols@[t][c], id as int)->Text_0;
    let y = sub_text(x, start, end);
    lemma_sub_call(db, env, k, t, i, c, f, three, args, st, ln, id);
    assert(input_wf(db, &env.inputs@[k]));
    lemma_single_ok(db, env, k, id);
    let row = env_row(db, env, single_tuple(env.inputs@.len() as nat, k, id));
    assert(eval_expr(db, row, view_expr(s)) == Ok::<Val, SqlError>(Val::Text(y)));
    assert(eval_expr(db, row, view_expr(o)) == Ok::<Val, SqlError>(Val::Text(lit)));
    if flipped {
        lemma_cmp_truth_flip(op, eop, Val::Text(lit), Val::Text(y));
    }
}

/// `s` is a call whose first argument evaluates, on the single tuple of every row `id < n` of input `k`, to row `id`
/// of the text column `txt` (two `SUBSTRING` leaves of the same column expression read the same rows; opaque).
#[verifier::opaque]
pub open spec fn sub_src<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, s: EExpr, txt: TxtCol, n: nat) -> bool {
    match s {
        EExpr::Call { f, args } => args@.len() >= 1 && forall|id: u32| (id as int) < n ==>
            #[trigger] eval_expr(db, env_row(db, env, single_tuple(env.inputs@.len() as nat, k, id)), view_expr(args@[0]))
                == Ok::<Val, SqlError>(Val::Text(txt_row(txt, id as int))),
        _ => false,
    }
}

proof fn lemma_sub_src_col<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, t: int, i: usize, c: int, s: EExpr, tc: TxtCol,
    n: nat)
    requires
        env_ok(env, db),
        0 <= k < env.inputs@.len(),
        env.inputs@[k] is Base,
        env.inputs@[k]->Base_0 == t,
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k as usize, c as usize),
        0 <= c <= usize::MAX,
        0 <= k <= usize::MAX,
        n == db.tables[t].len(),
        s matches EExpr::Call { f, args } && args@.len() >= 1 && args@[0] == EExpr::Col(i),
        forall|j: int| 0 <= j < n ==> #[trigger] tcol_value(env.tabs.cols@[t][c], j) == Val::Text(txt_row(tc, j)),
    ensures
        sub_src(db, env, k, s, tc, n),
{
    reveal(sub_src);
    match s {
        EExpr::Call { f, args } => {
            assert forall|id: u32| (id as int) < n implies #[trigger] eval_expr(db, env_row(db, env,
                single_tuple(env.inputs@.len() as nat, k, id)), view_expr(args@[0]))
                    == Ok::<Val, SqlError>(Val::Text(txt_row(tc, id as int))) by {
                lemma_col_cell(db, env, k, t, i as int, c, id);
                assert(tcol_value(env.tabs.cols@[t][c], id as int) == Val::Text(txt_row(tc, id as int)));
            }
        },
        _ => {},
    }
}

/// `SUBSTRING(column of input k FROM constant [FOR constant]) op constant text` (`flipped`: the constant on the left)
/// on a text column of any layout.
#[verifier::spinoff_prover]
fn sub_leaf<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, op: CmpOp, s: &'a EExpr, o: &'a EExpr, flipped: bool,
    Ghost(db): Ghost<Database>) -> (r: Option<Leaf>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && !(l is Like) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, sub_cmp(flipped, op, *s, *o), id) == Ok::<Truth, SqlError>(lv(l, id as int)),
        r matches Some(l) ==> (l matches Leaf::SubK { txt, .. } ==> sub_src(db, env, k as int, *s, txt, n as nat)),
{
    // offsets of text columns: txt_wf's quantifier chains o[i] to o[i + 1]; keep it folded here
    hide(txt_wf);
    let (f, args) = match s {
        EExpr::Call { f, args } => (f, args),
        _ => {
            return None;
        },
    };
    let three = match f {
        ScalarFn::Substring3 => true,
        ScalarFn::Substring2 => false,
        _ => {
            return None;
        },
    };
    let arity: usize = if three { 3 } else { 2 };
    if args.len() != arity {
        return None;
    }
    let (i, c) = col_of(env, k, &args[0])?;
    proof {
        lemma_col_cell(db, env, k as int, t as int, i as int, c as int, 0);
        lemma_table_cell(env.tabs, db, t as int, c as int, 0);
    }
    let sv = const_val(env, &args[1], Ghost(db))?;
    let st: i64 = match sv {
        SVal::Int(x) => x,
        _ => {
            return None;
        },
    };
    let mut ln: i64 = 0;
    let mut end: Option<i128> = None;
    if three {
        let lv2 = const_val(env, &args[2], Ghost(db))?;
        ln = match lv2 {
            SVal::Int(x) => x,
            _ => {
                return None;
            },
        };
        if ln < 0 {
            return None;
        }
        let sum: i128 = st as i128 + ln as i128;
        end = if sum > 0x7fff_ffffi128 { None } else { Some(sum) };
        proof {
            assert(forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==>
                #[trigger] eval_expr(db, env_row(db, env, tup), view_expr(args@[2])) == Ok::<Val, SqlError>(Val::Int(ln as int)));
        }
    }
    let start: i128 = st as i128;
    proof {
        assert(oend(end) == sub_end(three, st as int, ln as int));
    }
    let ov = const_val(env, o, Ghost(db))?;
    let lit = match ov {
        SVal::Text(cb) => bytes_vec(cb),
        _ => {
            return None;
        },
    };
    let ghost litg = lit@;
    proof {
        assert(ov@ == Val::Text(litg));
        assert(sv@ == Val::Int(st as int));
    }
    let eop = if flipped { flip(op) } else { op };
    let col = &env.tabs.cols[t][c];
    let l = match col {
        TCol::Dict { codes, offs, bytes } => dict_sub(eop, start, end, &lit, codes, offs, bytes, Ghost(n as int))?,
        _ => {
            let tc = txt_col(col, Ghost(n as nat))?;
            let l = Leaf::SubK { op: eop, txt: tc, start, end, lit };
            proof {
                assert forall|j: int| 0 <= j < n implies (#[trigger] tcol_value(*col, j)) is Text
                    && lv(l, j) == truth_of(cmp_holds(eop, lex_cmp(sub_text(tcol_value(*col, j)->Text_0, start, end), litg))) by {
                    assert(tcol_value(*col, j) == Val::Text(txt_row(tc, j)));
                }
                lemma_sub_src_col(db, env, k as int, t as int, i, c as int, *s, tc, n as nat);
            }
            l
        },
    };
    proof {
        assert(view_expr(*s) == Expr::Call { f: *f, args: view_exprs(args@) });
        assert forall|id: u32| (id as int) < n implies
            #[trigger] pred_at(db, env, k as int, sub_cmp(flipped, op, *s, *o), id) == Ok::<Truth, SqlError>(lv(l, id as int)) by {
            assert(tcol_value(*col, id as int) is Text);
            lemma_sub_row_pred(db, env, k as int, t as int, i, c as int, *f, three, args@, st as int, ln as int, op, eop, flipped,
                *s, *o, start, end, litg, l, id);
        }
    }
    Some(l)
}

// ------------------------------------------------------------------------------------------- SUBSTRING IN lists

/// One disjunct `SUBSTRING(column FROM .. [FOR ..]) = text constant` (either side) of an OR on input `k`: its `SubK`
/// leaf and the index of the column expression (`None` for another form or a dictionary-coded column).
#[verifier::spinoff_prover]
fn sub_disj<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, p: &'a EPred, Ghost(db): Ghost<Database>)
    -> (r: Option<(Leaf, usize)>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some((l, i)) ==> {
            &&& l matches Leaf::SubK { op, txt, start, end, lit } && op == CmpOp::Eq
                && forall|id: u32| (id as int) < n ==> #[trigger] eval_expr(db, env_row(db, env,
                    single_tuple(env.inputs@.len() as nat, k as int, id)), Expr::Col(i as nat))
                        == Ok::<Val, SqlError>(Val::Text(txt_row(txt, id as int)))
            &&& leaf_wf(l, n as nat)
            &&& forall|id: u32| (id as int) < n ==>
                #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(lv(l, id as int))
        },
{
    let (a, b) = match p {
        EPred::Cmp { op: CmpOp::Eq, a, b } => (a, b),
        _ => {
            return None;
        },
    };
    let flipped = if is_sub(a) {
        false
    } else if is_sub(b) {
        true
    } else {
        return None;
    };
    let (s, o) = if flipped { (b, a) } else { (a, b) };
    let l = sub_leaf(env, k, t, n, CmpOp::Eq, s, o, flipped, Ghost(db))?;
    let i = match s {
        EExpr::Call { args, .. } => {
            if args.len() < 1 {
                return None;
            }
            match &args[0] {
                EExpr::Col(i) => *i,
                _ => {
                    return None;
                },
            }
        },
        _ => {
            return None;
        },
    };
    match &l {
        Leaf::SubK { op: CmpOp::Eq, .. } => {},
        _ => {
            return None;
        },
    }
    proof {
        assert forall|id: u32| (id as int) < n implies
            #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(lv(l, id as int)) by {
            assert(pred_at(db, env, k as int, sub_cmp(flipped, CmpOp::Eq, *s, *o), id) == Ok::<Truth, SqlError>(lv(l, id as int)));
        }
        reveal(sub_src);
        assert(view_expr(EExpr::Col(i)) == Expr::Col(i as nat));
    }
    Some((l, i))
}

fn same_end(x: Option<i128>, y: Option<i128>) -> (r: bool)
    ensures r == (x == y),
{
    match (x, y) {
        (None, None) => true,
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}

fn first_disj<'a>(p: &'a EPred) -> (r: &'a EPred)
    decreases p,
{
    match p {
        EPred::Or(a, _) => first_disj(a),
        _ => p,
    }
}

/// Appends to `lits` the literals of a tree of ORs whose operands are all `SUBSTRING(Col(i) FROM start [..end]) =
/// literal` disjuncts (`false` for any other operand); the tree's truth on row `id` is whether the substring of row
/// `id` of `txt` (the rows of `Col(i)`) is one of the appended literals.
fn sub_or<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, p: &'a EPred, i: usize, start: i128, end: Option<i128>,
    lits: &mut Vec<Vec<u8>>, Ghost(txt): Ghost<TxtCol>, Ghost(db): Ghost<Database>) -> (r: bool)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
        forall|id: u32| (id as int) < n ==> #[trigger] eval_expr(db, env_row(db, env,
            single_tuple(env.inputs@.len() as nat, k as int, id)), Expr::Col(i as nat))
                == Ok::<Val, SqlError>(Val::Text(txt_row(txt, id as int))),
    ensures
        r ==> {
            &&& final(lits)@.len() >= old(lits)@.len()
            &&& forall|q: int| 0 <= q < old(lits)@.len() ==> #[trigger] final(lits)@[q] == old(lits)@[q]
            &&& forall|id: u32| (id as int) < n ==> #[trigger] pred_at(db, env, k as int, view_pred(*p), id)
                == Ok::<Truth, SqlError>(truth_of(in_rng(sub_text(txt_row(txt, id as int), start, end), final(lits)@,
                    old(lits)@.len() as int, final(lits)@.len() as int)))
        },
    decreases p,
{
    match p {
        EPred::Or(a, b) => {
            let ghost l0 = lits@;
            if !sub_or(env, k, t, n, a, i, start, end, lits, Ghost(txt), Ghost(db)) {
                return false;
            }
            let ghost l1 = lits@;
            if !sub_or(env, k, t, n, b, i, start, end, lits, Ghost(txt), Ghost(db)) {
                return false;
            }
            let ghost l2 = lits@;
            proof {
                reveal(in_rng);
                assert forall|q: int| 0 <= q < l0.len() implies #[trigger] l2[q] == l0[q] by {
                    assert(l2[q] == l1[q]);
                }
                assert forall|id: u32| (id as int) < n implies #[trigger] pred_at(db, env, k as int, view_pred(*p), id)
                    == Ok::<Truth, SqlError>(truth_of(in_rng(sub_text(txt_row(txt, id as int), start, end), l2,
                        l0.len() as int, l2.len() as int))) by {
                    let x = sub_text(txt_row(txt, id as int), start, end);
                    let ia = in_rng(x, l1, l0.len() as int, l1.len() as int);
                    let ib = in_rng(x, l2, l1.len() as int, l2.len() as int);
                    let iab = in_rng(x, l2, l0.len() as int, l2.len() as int);
                    assert(pred_at(db, env, k as int, view_pred(**a), id) == Ok::<Truth, SqlError>(truth_of(ia)));
                    assert(pred_at(db, env, k as int, view_pred(**b), id) == Ok::<Truth, SqlError>(truth_of(ib)));
                    if ia {
                        let q = choose|q: int| l0.len() <= q < l1.len() && (#[trigger] l1[q])@ == x;
                        assert(l2[q] == l1[q]);
                        assert(iab);
                    }
                    if ib {
                        let q = choose|q: int| l1.len() <= q < l2.len() && (#[trigger] l2[q])@ == x;
                        assert(iab);
                    }
                    if iab {
                        let q = choose|q: int| l0.len() <= q < l2.len() && (#[trigger] l2[q])@ == x;
                        if q < l1.len() {
                            assert(l2[q] == l1[q]);
                            assert(ia);
                        } else {
                            assert(ib);
                        }
                    }
                    assert(iab == (ia || ib));
                }
            }
            true
        },
        _ => {
            let (l, i2) = match sub_disj(env, k, t, n, p, Ghost(db)) {
                Some(x) => x,
                None => {
                    return false;
                },
            };
            if i2 != i {
                return false;
            }
            let ghost lg = l;
            match l {
                Leaf::SubK { op, txt: tx, start: s2, end: e2, lit } => {
                    if s2 != start || !same_end(e2, end) {
                        return false;
                    }
                    let ghost litg = lit@;
                    let ghost l0 = lits@;
                    lits.push(lit);
                    proof {
                        reveal(in_rng);
                        assert forall|q: int| 0 <= q < l0.len() implies #[trigger] lits@[q] == l0[q] by {}
                        assert forall|id: u32| (id as int) < n implies #[trigger] pred_at(db, env, k as int, view_pred(*p), id)
                            == Ok::<Truth, SqlError>(truth_of(in_rng(sub_text(txt_row(txt, id as int), start, end), lits@,
                                l0.len() as int, lits@.len() as int))) by {
                            assert(eval_expr(db, env_row(db, env, single_tuple(env.inputs@.len() as nat, k as int, id)),
                                Expr::Col(i as nat)) == Ok::<Val, SqlError>(Val::Text(txt_row(tx, id as int))));
                            assert(txt_row(tx, id as int) == txt_row(txt, id as int));
                            let x = sub_text(txt_row(txt, id as int), start, end);
                            crate::bridge::equality::lemma_lex_cmp_zero(x, litg);
                            assert(pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(lv(lg, id as int)));
                            assert(lits@[l0.len() as int]@ == litg);
                            if in_rng(x, lits@, l0.len() as int, lits@.len() as int) {
                                let q = choose|q: int| l0.len() <= q < lits@.len() && (#[trigger] lits@[q])@ == x;
                                assert(q == l0.len());
                            }
                        }
                    }
                    true
                },
                _ => false,
            }
        },
    }
}

/// An OR of at least two `SUBSTRING(column ..) = literal` disjuncts on one column and one substring (an IN list)
/// as one `SubIn` leaf: each row's substring is computed once (`None` for another form).
#[verifier::spinoff_prover]
fn sub_in_leaf<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, p: &'a EPred, Ghost(db): Ghost<Database>)
    -> (r: Option<Leaf>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(lv(l, id as int)),
{
    match p {
        EPred::Or(..) => {},
        _ => {
            return None;
        },
    }
    let (l0, i) = sub_disj(env, k, t, n, first_disj(p), Ghost(db))?;
    match l0 {
        Leaf::SubK { op, txt, start, end, lit } => {
            let mut lits: Vec<Vec<u8>> = Vec::new();
            if !sub_or(env, k, t, n, p, i, start, end, &mut lits, Ghost(txt), Ghost(db)) {
                return None;
            }
            let tab = code_tab(&lits);
            let l = Leaf::SubIn { txt, start, end, lits, tab };
            proof {
                reveal(sub_in_lv);
            }
            Some(l)
        },
        _ => None,
    }
}

fn sub_in_kern<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, p: &'a EPred, Ghost(db): Ghost<Database>)
    -> (r: Option<Kern>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(kn) ==> kern_wf(kn, n as nat) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)),
{
    let l = sub_in_leaf(env, k, t, n, p, Ghost(db))?;
    let kn = Kern::Leaf(l);
    proof {
        assert forall|id: u32| (id as int) < n implies
            #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)) by {
            assert(pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(lv(l, id as int)));
        }
    }
    Some(kn)
}

// ------------------------------------------------------------------------------------------- integer IN lists

/// One of the values `vals[lo..hi]` is `x` (opaque: keeps the OR proofs small).
#[verifier::opaque]
pub open spec fn in_vals(vals: Seq<i64>, lo: int, hi: int, x: int) -> bool {
    exists|q: int| lo <= q < hi && (#[trigger] vals[q]) as int == x
}

/// The column expression of a disjunct `Col(_) = e` or `e = Col(_)` (`None` for another form).
fn eq_col_side<'a>(p: &'a EPred) -> (r: Option<&'a EExpr>)
{
    match p {
        EPred::Cmp { op: CmpOp::Eq, a, b } => {
            match a {
                EExpr::Col(_) => Some(a),
                _ => match b {
                    EExpr::Col(_) => Some(b),
                    _ => None,
                },
            }
        },
        _ => None,
    }
}

/// Appends to `vals` the stored integers of the disjuncts of a tree of ORs whose operands are all `Col(i) =
/// constant` (either side; a constant no stored integer equals appends nothing); `false` for any other operand. The
/// tree's truth on row `id` is whether the stored integer of row `id` (`col`, read as family `fam` at scale `sc`)
/// is one of the appended values.
fn int_or<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, p: &'a EPred, i: usize, fam: u8, sc: u32,
    vals: &mut Vec<i64>, Ghost(col): Ghost<NCol>, Ghost(db): Ghost<Database>) -> (r: bool)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        fam <= 2,
        forall|id: u32| (id as int) < n ==> #[trigger] eval_expr(db, env_row(db, env,
            single_tuple(env.inputs@.len() as nat, k as int, id)), Expr::Col(i as nat))
                == Ok::<Val, SqlError>(fam_val(fam, sc, ncol_val(col, id as int))),
    ensures
        r ==> {
            &&& final(vals)@.len() >= old(vals)@.len()
            &&& forall|q: int| 0 <= q < old(vals)@.len() ==> #[trigger] final(vals)@[q] == old(vals)@[q]
            &&& forall|id: u32| (id as int) < n ==> #[trigger] pred_at(db, env, k as int, view_pred(*p), id)
                == Ok::<Truth, SqlError>(truth_of(in_vals(final(vals)@, old(vals)@.len() as int, final(vals)@.len() as int,
                    ncol_val(col, id as int))))
        },
    decreases p,
{
    match p {
        EPred::Or(a, b) => {
            let ghost l0 = vals@;
            if !int_or(env, k, t, n, a, i, fam, sc, vals, Ghost(col), Ghost(db)) {
                return false;
            }
            let ghost l1 = vals@;
            if !int_or(env, k, t, n, b, i, fam, sc, vals, Ghost(col), Ghost(db)) {
                return false;
            }
            let ghost l2 = vals@;
            proof {
                reveal(in_vals);
                assert forall|q: int| 0 <= q < l0.len() implies #[trigger] l2[q] == l0[q] by {
                    assert(l2[q] == l1[q]);
                }
                assert forall|id: u32| (id as int) < n implies #[trigger] pred_at(db, env, k as int, view_pred(*p), id)
                    == Ok::<Truth, SqlError>(truth_of(in_vals(l2, l0.len() as int, l2.len() as int, ncol_val(col, id as int)))) by {
                    let x = ncol_val(col, id as int);
                    let ia = in_vals(l1, l0.len() as int, l1.len() as int, x);
                    let ib = in_vals(l2, l1.len() as int, l2.len() as int, x);
                    let iab = in_vals(l2, l0.len() as int, l2.len() as int, x);
                    assert(pred_at(db, env, k as int, view_pred(**a), id) == Ok::<Truth, SqlError>(truth_of(ia)));
                    assert(pred_at(db, env, k as int, view_pred(**b), id) == Ok::<Truth, SqlError>(truth_of(ib)));
                    if ia {
                        let q = choose|q: int| l0.len() <= q < l1.len() && (#[trigger] l1[q]) as int == x;
                        assert(l2[q] == l1[q]);
                        assert(iab);
                    }
                    if ib {
                        let q = choose|q: int| l1.len() <= q < l2.len() && (#[trigger] l2[q]) as int == x;
                        assert(iab);
                    }
                    if iab {
                        let q = choose|q: int| l0.len() <= q < l2.len() && (#[trigger] l2[q]) as int == x;
                        if q < l1.len() {
                            assert(l2[q] == l1[q]);
                            assert(ia);
                        } else {
                            assert(ib);
                        }
                    }
                    assert(iab == (ia || ib));
                }
            }
            true
        },
        EPred::Cmp { op: CmpOp::Eq, a, b } => {
            let flipped = match a {
                EExpr::Col(ia) => {
                    if *ia != i {
                        return false;
                    }
                    false
                },
                _ => match b {
                    EExpr::Col(ib) => {
                        if *ib != i {
                            return false;
                        }
                        true
                    },
                    _ => {
                        return false;
                    },
                },
            };
            let ce: &'a EExpr = if flipped { a } else { b };
            let v = match const_val(env, ce, Ghost(db)) {
                Some(v) => v,
                None => {
                    return false;
                },
            };
            match v {
                SVal::Null => {
                    return false;
                },
                _ => {},
            }
            let (q, h) = match const_threshold(fam, sc, v) {
                Some(x) => x,
                None => {
                    return false;
                },
            };
            let ghost l0 = vals@;
            if !h {
                if q < i64::MIN as i128 || q > i64::MAX as i128 {
                    return false;
                }
                vals.push(q as i64);
            }
            proof {
                reveal(in_vals);
                assert forall|q2: int| 0 <= q2 < l0.len() implies #[trigger] vals@[q2] == l0[q2] by {}
                assert forall|id: u32| (id as int) < n implies #[trigger] pred_at(db, env, k as int, view_pred(*p), id)
                    == Ok::<Truth, SqlError>(truth_of(in_vals(vals@, l0.len() as int, vals@.len() as int,
                        ncol_val(col, id as int)))) by {
                    let x = ncol_val(col, id as int);
                    let xv = fam_val(fam, sc, x);
                    assert(input_wf(db, &env.inputs@[k as int]));
                    lemma_single_ok(db, env, k as int, id);
                    let row = env_row(db, env, single_tuple(env.inputs@.len() as nat, k as int, id));
                    assert(eval_expr(db, row, view_expr(*ce)) == Ok::<Val, SqlError>(v@));
                    assert(view_expr(EExpr::Col(i)) == Expr::Col(i as nat));
                    assert(eval_expr(db, row, Expr::Col(i as nat)) == Ok::<Val, SqlError>(xv));
                    assert(compare(xv, v@) == Some(ord_half(x, q as int, h)));
                    assert(!(v@ is Null));
                    let hit = in_vals(vals@, l0.len() as int, vals@.len() as int, x);
                    if hit {
                        let w = choose|w: int| l0.len() <= w < vals@.len() && (#[trigger] vals@[w]) as int == x;
                        assert(w == l0.len());
                        assert(!h && x == q);
                    }
                    if !h && x == q {
                        assert(vals@[l0.len() as int] as int == x);
                    }
                    assert(cmp_truth(CmpOp::Eq, xv, v@) == Ok::<Truth, SqlError>(truth_of(hit)));
                    if flipped {
                        lemma_cmp_truth_flip(CmpOp::Eq, CmpOp::Eq, xv, v@);
                        assert(view_expr(*b) == Expr::Col(i as nat));
                    } else {
                        assert(view_expr(*a) == Expr::Col(i as nat));
                    }
                }
            }
            true
        },
        _ => false,
    }
}

/// The widest value range an IN-list bit set covers.
const IN_SET_SPAN: i128 = 0x1_0000;

/// An OR of at least two `column = constant` disjuncts on one integer-family column of input `k` (an IN list) as one
/// `Bits` leaf: each row costs one bit lookup (`None` for another form or constants spread wider than `IN_SET_SPAN`).
#[verifier::spinoff_prover]
fn int_in_leaf<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, p: &'a EPred, Ghost(db): Ghost<Database>)
    -> (r: Option<Leaf>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && !(l is Like) && !(l is SubK) && !(l is SubIn)
            && forall|id: u32| (id as int) < n ==>
                #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(lv(l, id as int)),
{
    match p {
        EPred::Or(..) => {},
        _ => {
            return None;
        },
    }
    let ce = eq_col_side(first_disj(p))?;
    let (i, c) = col_of(env, k, ce)?;
    proof {
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(table_ok(env.tabs, db, t as int));
        lemma_col_cell(db, env, k as int, t as int, i as int, c as int, 0);
        lemma_table_cell(env.tabs, db, t as int, c as int, 0);
    }
    let s = &env.tabs.cols[t][c];
    let (col, fam, sc) = int_col(s)?;
    proof {
        assert forall|id: u32| (id as int) < n implies #[trigger] eval_expr(db, env_row(db, env,
            single_tuple(env.inputs@.len() as nat, k as int, id)), Expr::Col(i as nat))
                == Ok::<Val, SqlError>(fam_val(fam, sc, ncol_val(col, id as int))) by {
            lemma_col_cell(db, env, k as int, t as int, i as int, c as int, id);
            assert(tcol_value(*s, id as int) == fam_val(fam, sc, ncol_val(col, id as int)));
        }
    }
    let mut vals: Vec<i64> = Vec::new();
    if !int_or(env, k, t, n, p, i, fam, sc, &mut vals, Ghost(col), Ghost(db)) {
        return None;
    }
    if vals.len() == 0 {
        return None;
    }
    let mut lo = vals[0];
    let mut hi = vals[0];
    let mut j: usize = 1;
    while j < vals.len()
        decreases vals.len() - j,
    {
        if vals[j] < lo {
            lo = vals[j];
        }
        if vals[j] > hi {
            hi = vals[j];
        }
        j = j + 1;
    }
    if hi as i128 - lo as i128 >= IN_SET_SPAN {
        return None;
    }
    let set = build_set(&vals)?;
    let ghost gs = set;
    let IntSet { lo: slo, bits } = set;
    let l = Leaf::Bits { col, lo: slo, bits, neg: false };
    proof {
        reveal(in_vals);
        assert forall|id: u32| (id as int) < n implies
            #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(lv(l, id as int)) by {
            let x = ncol_val(col, id as int);
            assert(set_has(gs, x) == vals_has(vals@, vals@.len() as int, x));
            if vals_has(vals@, vals@.len() as int, x) {
                let w = choose|w: int| 0 <= w < vals@.len() && #[trigger] vals@[w] as int == x;
                assert(in_vals(vals@, 0, vals@.len() as int, x));
            }
            if in_vals(vals@, 0, vals@.len() as int, x) {
                let w = choose|w: int| 0 <= w < vals@.len() && (#[trigger] vals@[w]) as int == x;
                assert(vals_has(vals@, vals@.len() as int, x));
            }
        }
    }
    Some(l)
}

fn int_in_kern<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, p: &'a EPred, Ghost(db): Ghost<Database>)
    -> (r: Option<Kern>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(kn) ==> kern_wf(kn, n as nat) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)),
{
    let l = int_in_leaf(env, k, t, n, p, Ghost(db))?;
    let kn = Kern::Leaf(l);
    proof {
        assert forall|id: u32| (id as int) < n implies
            #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)) by {
            assert(pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(lv(l, id as int)));
        }
    }
    Some(kn)
}

// ------------------------------------------------------------------------------------------- dictionary and NULL leaves

/// The truth per code of `entry op cb` on a sorted dictionary: one code range (`dictionary_search::dk_cmp_codes`), the NULL
/// code (last) `Unknown`.
fn cmp_tab(op: CmpOp, offs: &[u64], bytes: &[u8], cb: &[u8]) -> (tab: Vec<Truth>)
    requires dk_dict_wf(offs@, bytes@),
    ensures
        tab@.len() == offs@.len(),
        tab@[offs@.len() - 1] == Truth::Unknown,
        forall|e: int| 0 <= e < offs@.len() - 1 ==>
            #[trigger] tab@[e] == truth_of(cmp_holds(op, lex_cmp(dk_entry(offs@, bytes@, e), cb@))),
{
    let ne = offs.len() - 1;
    let (lo, hi, neg) = crate::agent::storage_access::dictionary_search::dk_cmp_codes(op, offs, bytes, cb);
    let mut tab: Vec<Truth> = Vec::with_capacity(ne + 1);
    let mut e: usize = 0;
    while e < ne
        invariant
            ne == offs@.len() - 1,
            crate::agent::storage_access::dictionary_search::dk_range_ok(offs@, bytes@, cb@, op, lo as int, hi as int, neg),
            e <= ne,
            tab@.len() == e,
            forall|q: int| 0 <= q < e ==> #[trigger] tab@[q] == truth_of(cmp_holds(op, lex_cmp(dk_entry(offs@, bytes@, q), cb@))),
        decreases ne - e,
    {
        tab.push(tr((lo <= e && e < hi) != neg));
        e = e + 1;
    }
    tab.push(Truth::Unknown);
    tab
}

fn or_tabs(a: &Vec<Truth>, b: &Vec<Truth>) -> (r: Vec<Truth>)
    requires a@.len() == b@.len(),
    ensures r@.len() == a@.len(), forall|e: int| 0 <= e < a@.len() ==> #[trigger] r@[e] == truth_or(a@[e], b@[e]),
{
    let m = a.len();
    let mut r: Vec<Truth> = Vec::with_capacity(m);
    let mut e: usize = 0;
    while e < m
        invariant
            m == a@.len(),
            a@.len() == b@.len(),
            e <= m,
            r@.len() == e,
            forall|q: int| 0 <= q < e ==> #[trigger] r@[q] == truth_or(a@[q], b@[q]),
        decreases m - e,
    {
        r.push(t_or(a[e], b[e]));
        e = e + 1;
    }
    r
}

/// The column side of a comparison (`None` for another form).
fn cmp_col_side<'a>(p: &'a EPred) -> (r: Option<&'a EExpr>)
{
    match p {
        EPred::Cmp { a, b, .. } => {
            match a {
                EExpr::Col(_) => Some(a),
                _ => match b {
                    EExpr::Col(_) => Some(b),
                    _ => None,
                },
            }
        },
        _ => None,
    }
}

/// A tree of ORs whose operands all compare position `i` (a sorted-dictionary column of input `k`) with a constant
/// (either side, any operator) as one truth per code, the NULL code last (e.g. an IN list; `None` for another
/// operand or a constant that is neither text nor NULL).
#[verifier::spinoff_prover]
fn dk_or_tab<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, p: &'a EPred, i: usize, codes: &Codes,
    offs: &'static [u64], bytes: &'static [u8], Ghost(db): Ghost<Database>) -> (r: Option<Vec<Truth>>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        dk_wf(*codes, offs@, bytes@, n as int),
        forall|id: u32| (id as int) < n ==> #[trigger] eval_expr(db, env_row(db, env,
            single_tuple(env.inputs@.len() as nat, k as int, id)), Expr::Col(i as nat))
                == Ok::<Val, SqlError>(dk_value(*codes, offs@, bytes@, id as int)),
    ensures
        r matches Some(tab) ==> tab@.len() == offs@.len() && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(tab@[codes_at(*codes, id as int)]),
    decreases p,
{
    proof {
        lemma_dk_wf(*codes, offs@, bytes@, n as int);
    }
    match p {
        EPred::Or(a, b) => {
            let ta = dk_or_tab(env, k, t, n, a, i, codes, offs, bytes, Ghost(db))?;
            let tb = dk_or_tab(env, k, t, n, b, i, codes, offs, bytes, Ghost(db))?;
            let m = or_tabs(&ta, &tb);
            proof {
                assert forall|id: u32| (id as int) < n implies
                    #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(m@[codes_at(*codes, id as int)]) by {
                    let x = codes_at(*codes, id as int);
                    assert(0 <= x < offs@.len());
                    assert(pred_at(db, env, k as int, view_pred(**a), id) == Ok::<Truth, SqlError>(ta@[x]));
                    assert(pred_at(db, env, k as int, view_pred(**b), id) == Ok::<Truth, SqlError>(tb@[x]));
                }
            }
            Some(m)
        },
        EPred::Cmp { op, a, b } => {
            let flipped = match a {
                EExpr::Col(ia) => {
                    if *ia != i {
                        return None;
                    }
                    false
                },
                _ => match b {
                    EExpr::Col(ib) => {
                        if *ib != i {
                            return None;
                        }
                        true
                    },
                    _ => {
                        return None;
                    },
                },
            };
            let ce: &'a EExpr = if flipped { a } else { b };
            let fop = if flipped { flip(*op) } else { *op };
            proof {
                assert(forall|c: int| #[trigger] cmp_holds(*op, c) == cmp_holds(fop, -c) || !flipped);
            }
            let v = const_val(env, ce, Ghost(db))?;
            let ne = offs.len() - 1;
            let tab = match v {
                SVal::Text(cb) => cmp_tab(fop, offs, bytes, cb),
                SVal::Null => {
                    let m = offs.len();
                    let mut u: Vec<Truth> = Vec::with_capacity(m);
                    let mut e: usize = 0;
                    while e < m
                        invariant m == offs@.len(), e <= m, u@.len() == e,
                            forall|q: int| 0 <= q < e ==> #[trigger] u@[q] == Truth::Unknown,
                        decreases m - e,
                    {
                        u.push(Truth::Unknown);
                        e = e + 1;
                    }
                    u
                },
                _ => {
                    return None;
                },
            };
            proof {
                assert forall|id: u32| (id as int) < n implies
                    #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(tab@[codes_at(*codes, id as int)]) by {
                    let x = codes_at(*codes, id as int);
                    let xv = dk_value(*codes, offs@, bytes@, id as int);
                    lemma_dk_value(*codes, offs@, bytes@, id as int);
                    assert(0 <= x <= ne);
                    assert(input_wf(db, &env.inputs@[k as int]));
                    lemma_single_ok(db, env, k as int, id);
                    let row = env_row(db, env, single_tuple(env.inputs@.len() as nat, k as int, id));
                    assert(eval_expr(db, row, view_expr(*ce)) == Ok::<Val, SqlError>(v@));
                    assert(view_expr(EExpr::Col(i)) == Expr::Col(i as nat));
                    assert(eval_expr(db, row, Expr::Col(i as nat)) == Ok::<Val, SqlError>(xv));
                    assert(cmp_truth(fop, xv, v@) == Ok::<Truth, SqlError>(tab@[x])) by {
                        if x != ne && !(v@ is Null) {
                            assert(xv == Val::Text(dk_entry(offs@, bytes@, x)));
                        }
                    }
                    if flipped {
                        lemma_cmp_truth_flip(*op, fop, v@, xv);
                        assert(view_expr(*b) == Expr::Col(i as nat));
                    } else {
                        assert(view_expr(*a) == Expr::Col(i as nat));
                    }
                }
            }
            Some(tab)
        },
        _ => None,
    }
}

/// An OR of comparisons of one sorted-dictionary column of input `k` with constants (an IN list, `col = a OR col
/// < b`, ...) as one `DkTab` leaf: one truth lookup per row.
#[verifier::spinoff_prover]
fn dk_in_kern<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, p: &'a EPred, Ghost(db): Ghost<Database>)
    -> (r: Option<Kern>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(kn) ==> kern_wf(kn, n as nat) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)),
{
    match p {
        EPred::Or(..) => {},
        _ => {
            return None;
        },
    }
    let ce = cmp_col_side(first_disj(p))?;
    let (i, c) = col_of(env, k, ce)?;
    proof {
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(table_ok(env.tabs, db, t as int));
        lemma_col_cell(db, env, k as int, t as int, i as int, c as int, 0);
        lemma_table_cell(env.tabs, db, t as int, c as int, 0);
    }
    let s = &env.tabs.cols[t][c];
    match s {
        TCol::Dk { codes, offs, bytes } => {
            proof {
                assert forall|id: u32| (id as int) < n implies #[trigger] eval_expr(db, env_row(db, env,
                    single_tuple(env.inputs@.len() as nat, k as int, id)), Expr::Col(i as nat))
                        == Ok::<Val, SqlError>(dk_value(*codes, offs@, bytes@, id as int)) by {
                    lemma_col_cell(db, env, k as int, t as int, i as int, c as int, id);
                }
            }
            let tab = dk_or_tab(env, k, t, n, p, i, codes, offs, bytes, Ghost(db))?;
            let kn = Kern::Leaf(Leaf::Nk(NLeaf::DkTab { codes: codes_copy(codes), tab }));
            proof {
                reveal(nlv);
                reveal(nleaf_wf);
                lemma_dk_wf(*codes, offs@, bytes@, n as int);
            }
            Some(kn)
        },
        _ => None,
    }
}

/// `IsNull(e)` for a column `e` of input `k`: the NULL code of a sorted-dictionary column, the validity of a
/// nullable column, `False` on any other column (it holds no NULL).
#[verifier::spinoff_prover]
fn null_leaf<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, e: &'a EExpr, Ghost(db): Ghost<Database>) -> (r: Option<Leaf>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(l) ==> leaf_wf(l, n as nat) && !(l is Like) && !(l is SubK) && !(l is SubIn)
            && forall|id: u32| (id as int) < n ==>
                #[trigger] pred_at(db, env, k as int, Pred::IsNull(view_expr(*e)), id) == Ok::<Truth, SqlError>(lv(l, id as int)),
{
    let (i, c) = col_of(env, k, e)?;
    proof {
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(table_ok(env.tabs, db, t as int));
        lemma_col_cell(db, env, k as int, t as int, i as int, c as int, 0);
        lemma_table_cell(env.tabs, db, t as int, c as int, 0);
        assert(view_expr(*e) == Expr::Col(i as nat));
    }
    let s = &env.tabs.cols[t][c];
    let l = match s {
        TCol::Dk { codes, offs, bytes } => {
            proof {
                lemma_dk_wf(*codes, offs@, bytes@, n as int);
            }
            let ne = offs.len() - 1;
            let l = Leaf::Nk(NLeaf::DkR { codes: codes_copy(codes), lo: 0, hi: 0, neg: false, nc: ne as u64, nt: Truth::True });
            proof {
                reveal(nlv);
                reveal(nleaf_wf);
                assert forall|id: u32| (id as int) < n implies
                    #[trigger] pred_at(db, env, k as int, Pred::IsNull(view_expr(*e)), id) == Ok::<Truth, SqlError>(lv(l, id as int)) by {
                    lemma_col_cell(db, env, k as int, t as int, i as int, c as int, id);
                    lemma_dk_value(*codes, offs@, bytes@, id as int);
                }
            }
            l
        },
        TCol::Nul(sl, valid) => {
            proof {
                lemma_nul_wf(*sl, valid@, n as int);
            }
            let l = Leaf::Nk(NLeaf::NulIs { valid: *valid, neg: false });
            proof {
                reveal(nlv);
                reveal(nleaf_wf);
                assert forall|id: u32| (id as int) < n implies
                    #[trigger] pred_at(db, env, k as int, Pred::IsNull(view_expr(*e)), id) == Ok::<Truth, SqlError>(lv(l, id as int)) by {
                    lemma_col_cell(db, env, k as int, t as int, i as int, c as int, id);
                    lemma_nul_value(*sl, valid@, id as int);
                }
            }
            l
        },
        _ => {
            let l = Leaf::Const(Truth::False);
            proof {
                assert forall|id: u32| (id as int) < n implies
                    #[trigger] pred_at(db, env, k as int, Pred::IsNull(view_expr(*e)), id) == Ok::<Truth, SqlError>(lv(l, id as int)) by {
                    lemma_col_cell(db, env, k as int, t as int, i as int, c as int, id);
                    assert(!(tcol_value(*s, id as int) is Null));
                }
            }
            l
        },
    };
    Some(l)
}

/// An OR over one column as one leaf: SUBSTRING IN lists (`sub_in_kern`), integer IN lists (`int_in_kern`),
/// comparisons of a sorted-dictionary column (`dk_in_kern`).
fn set_kern<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, p: &'a EPred, Ghost(db): Ghost<Database>)
    -> (r: Option<Kern>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(kn) ==> kern_wf(kn, n as nat) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)),
{
    match sub_in_kern(env, k, t, n, p, Ghost(db)) {
        Some(kn) => {
            return Some(kn);
        },
        None => {},
    }
    match int_in_kern(env, k, t, n, p, Ghost(db)) {
        Some(kn) => {
            return Some(kn);
        },
        None => {},
    }
    dk_in_kern(env, k, t, n, p, Ghost(db))
}

fn null_kern<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, p: &'a EPred, Ghost(db): Ghost<Database>)
    -> (r: Option<Kern>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(kn) ==> kern_wf(kn, n as nat) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)),
{
    match p {
        EPred::IsNull(e) => {
            let l = null_leaf(env, k, t, n, e, Ghost(db))?;
            let kn = Kern::Leaf(l);
            proof {
                assert forall|id: u32| (id as int) < n implies
                    #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)) by {
                    assert(pred_at(db, env, k as int, Pred::IsNull(view_expr(*e)), id) == Ok::<Truth, SqlError>(lv(l, id as int)));
                }
            }
            Some(kn)
        },
        _ => None,
    }
}

/// `NOT` of a kernel: a dictionary, nullable-column or constant leaf negated as one leaf of the same kind (Kleene
/// NOT: a NULL row's `Unknown` stays `Unknown`), any other kernel under `Kern::Not`.
fn not_kern(k: Kern, Ghost(n): Ghost<nat>) -> (r: Kern)
    requires kern_wf(k, n),
    ensures
        kern_wf(r, n),
        forall|j: int| 0 <= j < n ==> #[trigger] kv(r, j) == truth_not(kv(k, j)),
{
    let neg: Option<Kern> = match &k {
        Kern::Leaf(Leaf::Nk(x)) => Some(Kern::Leaf(Leaf::Nk(nleaf_neg(x, Ghost(n))))),
        Kern::Leaf(Leaf::Const(t)) => Some(Kern::Leaf(Leaf::Const(t_not(*t)))),
        _ => None,
    };
    match neg {
        Some(x) => x,
        None => Kern::Not(Box::new(k)),
    }
}

/// A comparison, `IS NULL` or LIKE condition as a one-leaf kernel.
#[verifier::spinoff_prover]
fn leaf_kern<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, p: &'a EPred, Ghost(db): Ghost<Database>) -> (r: Option<Kern>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(kn) ==> kern_wf(kn, n as nat) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)),
{
    match p {
        EPred::Cmp { op, a, b } => {
            let l = cmp_leaf(env, k, t, n, *op, a, b, Ghost(db))?;
            let kn = Kern::Leaf(l);
            proof {
                assert forall|id: u32| (id as int) < n implies
                    #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)) by {
                    assert(pred_at(db, env, k as int, Pred::Cmp { op: *op, a: view_expr(*a), b: view_expr(*b) }, id)
                        == Ok::<Truth, SqlError>(lv(l, id as int)));
                }
            }
            Some(kn)
        },
        EPred::IsNull(_) => null_kern(env, k, t, n, p, Ghost(db)),
        EPred::OfBool(e) => {
            let l = like_leaf(env, k, t, n, e, Ghost(db))?;
            let kn = Kern::Leaf(l);
            proof {
                assert forall|id: u32| (id as int) < n implies
                    #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)) by {
                    assert(pred_at(db, env, k as int, Pred::OfBool(view_expr(*e)), id) == Ok::<Truth, SqlError>(lv(l, id as int)));
                }
            }
            Some(kn)
        },
        _ => None,
    }
}

/// The kernel of condition `p` on input `k` (base table `t` of `n > 0` rows), or `None` for an unsupported form.
#[verifier::spinoff_prover]
fn compile<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, n: usize, p: &'a EPred, Ghost(db): Ghost<Database>) -> (r: Option<Kern>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        env.inputs@[k as int]->Base_0 == t,
        n == db.tables[t as int].len(),
        n > 0,
    ensures
        r matches Some(kn) ==> kern_wf(kn, n as nat) && forall|id: u32| (id as int) < n ==>
            #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)),
    decreases p,
{
    match p {
        EPred::Cmp { .. } => leaf_kern(env, k, t, n, p, Ghost(db)),
        EPred::And(a, b) => {
            let ka = compile(env, k, t, n, a, Ghost(db))?;
            let kb = compile(env, k, t, n, b, Ghost(db))?;
            let kn = Kern::And(Box::new(ka), Box::new(kb));
            proof {
                assert forall|id: u32| (id as int) < n implies
                    #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)) by {
                    assert(pred_at(db, env, k as int, view_pred(**a), id) == Ok::<Truth, SqlError>(kv(ka, id as int)));
                    assert(pred_at(db, env, k as int, view_pred(**b), id) == Ok::<Truth, SqlError>(kv(kb, id as int)));
                }
            }
            Some(kn)
        },
        EPred::Or(a, b) => {
            match set_kern(env, k, t, n, p, Ghost(db)) {
                Some(kn) => {
                    return Some(kn);
                },
                None => {},
            }
            let ka = compile(env, k, t, n, a, Ghost(db))?;
            let kb = compile(env, k, t, n, b, Ghost(db))?;
            let kn = Kern::Or(Box::new(ka), Box::new(kb));
            proof {
                assert forall|id: u32| (id as int) < n implies
                    #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)) by {
                    assert(pred_at(db, env, k as int, view_pred(**a), id) == Ok::<Truth, SqlError>(kv(ka, id as int)));
                    assert(pred_at(db, env, k as int, view_pred(**b), id) == Ok::<Truth, SqlError>(kv(kb, id as int)));
                }
            }
            Some(kn)
        },
        EPred::Not(a) => {
            let ka = compile(env, k, t, n, a, Ghost(db))?;
            let ghost kag = ka;
            let kn = not_kern(ka, Ghost(n as nat));
            proof {
                assert forall|id: u32| (id as int) < n implies
                    #[trigger] pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kn, id as int)) by {
                    assert(pred_at(db, env, k as int, view_pred(**a), id) == Ok::<Truth, SqlError>(kv(kag, id as int)));
                    assert(kv(kn, id as int) == truth_not(kv(kag, id as int)));
                }
            }
            Some(kn)
        },
        EPred::IsNull(_) => leaf_kern(env, k, t, n, p, Ghost(db)),
        EPred::OfBool(_) => leaf_kern(env, k, t, n, p, Ghost(db)),
        _ => None,
    }
}

// ------------------------------------------------------------------------------------------- set membership

/// The kernel of the membership (negated when `neg`) of the value of `key` in the dense integer set `set` on the rows
/// of base input `k` (the kernel shares the set's bits), when `key` is an integer column of input `k`
/// (`None` otherwise, or for an empty input).
pub fn bits_kern<'a, 'b>(env: &Env<'a, 'b>, k: usize, key: &EExpr, set: &IntSet, neg: bool, Ghost(db): Ghost<Database>)
    -> (r: Option<Kern>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
    ensures
        r matches Some(kn) ==> {
            &&& kern_wf(kn, input_len(db, &env.inputs@[k as int]))
            &&& !has_like(kn)
            &&& *key matches EExpr::Col(i) && env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len()
                && env.posmap@[i - env.ctx@.len()].0 == k
            &&& forall|id: u32| (id as int) < input_len(db, &env.inputs@[k as int]) ==>
                #[trigger] kv(kn, id as int) == truth_of(set_has(*set,
                    key_val(db, env_row(db, env, single_tuple(env.inputs@.len() as nat, k as int, id)), *key)) != neg)
        },
{
    let t = match &env.inputs[k] {
        Input::Base(t) => *t,
        Input::Mat(_) => {
            return None;
        },
    };
    proof {
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(table_ok(env.tabs, db, t as int));
    }
    let n = env.tabs.rows[t];
    if n == 0 {
        return None;
    }
    let (i, c) = col_of(env, k, key)?;
    proof {
        lemma_col_cell(db, env, k as int, t as int, i as int, c as int, 0);
        lemma_table_cell(env.tabs, db, t as int, c as int, 0);
    }
    let s = &env.tabs.cols[t][c];
    let (col, fam, sc) = int_col(s)?;
    if fam != 0 {
        return None;
    }
    let bits = set.bits.clone();
    let kn = Kern::Leaf(Leaf::Bits { col, lo: set.lo, bits, neg });
    proof {
        assert forall|id: u32| (id as int) < n implies #[trigger] kv(kn, id as int) == truth_of(set_has(*set,
            key_val(db, env_row(db, env, single_tuple(env.inputs@.len() as nat, k as int, id)), *key)) != neg) by {
            lemma_col_cell(db, env, k as int, t as int, i as int, c as int, id);
            assert(tcol_value(*s, id as int) == fam_val(fam, sc, ncol_val(col, id as int)));
        }
    }
    Some(kn)
}

// ------------------------------------------------------------------------------------------- the entry point

/// The ids (strictly increasing) of the rows of base input `k` on which condition `p` is `True` (within `cands`
/// when given), for the supported forms; `None` for another form or a LIKE row outside the ASCII fast path (the
/// caller then uses the generic path). Uses up to `workers` threads on large inputs.
pub fn kernel_filter<'a, 'b>(env: &Env<'a, 'b>, k: usize, p: &'a EPred, cands: Option<&Vec<u32>>, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Vec<u32>>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        1 <= workers <= MAX_WORKERS,
        cands matches Some(c) ==> {
            &&& forall|i: int, j: int| 0 <= i < j < c@.len() ==> c@[i] < c@[j]
            &&& forall|i: int| 0 <= i < c@.len() ==> (#[trigger] c@[i] as int) < input_len(db, &env.inputs@[k as int])
        },
    ensures
        r matches Some(ids) ==> {
            &&& forall|i: int, j: int| 0 <= i < j < ids@.len() ==> ids@[i] < ids@[j]
            &&& forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < input_len(db, &env.inputs@[k as int])
            &&& cands matches Some(c) ==> forall|i: int| 0 <= i < ids@.len() ==> c@.contains(#[trigger] ids@[i])
            &&& forall|id: u32|
                #![trigger ids@.contains(id)]
                #![trigger conj_true(db, env, single_tuple(env.inputs@.len() as nat, k as int, id), view_pred(*p))]
                (id as int) < input_len(db, &env.inputs@[k as int]) && (cands is None || cands->Some_0@.contains(id)) ==>
                    (ids@.contains(id) <==> conj_true(db, env, single_tuple(env.inputs@.len() as nat, k as int, id), view_pred(*p)))
        },
{
    let t = match &env.inputs[k] {
        Input::Base(t) => *t,
        Input::Mat(_) => {
            return None;
        },
    };
    proof {
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(table_ok(env.tabs, db, t as int));
    }
    let n = env.tabs.rows[t];
    if n == 0 {
        let e: Vec<u32> = Vec::new();
        return Some(e);
    }
    let kern = compile(env, k, t, n, p, Ghost(db))?;
    let ghost kg = kern;
    let ghost src = src_of(cands, n as nat);
    proof {
        lemma_rng_ids(n as int);
        assert(ids_below(src, n as nat));
    }
    let ids = run_scan(kern, n, cands, workers, dispatch)?;
    proof {
        lemma_filt_props(kg, src);
        assert(incr(src));
        assert forall|i: int| 0 <= i < ids@.len() implies (#[trigger] ids@[i] as int) < input_len(db, &env.inputs@[k as int]) by {
            assert(src.contains(ids@[i]));
            let w = choose|w: int| 0 <= w < src.len() && src[w] == ids@[i];
        }
        assert forall|id: u32|
            (id as int) < input_len(db, &env.inputs@[k as int]) && (cands is None || cands->Some_0@.contains(id)) implies
                (ids@.contains(id) <==> conj_true(db, env, single_tuple(env.inputs@.len() as nat, k as int, id), view_pred(*p))) by {
            assert(src.contains(id));
            assert(pred_at(db, env, k as int, view_pred(*p), id) == Ok::<Truth, SqlError>(kv(kg, id as int)));
        }
    }
    Some(ids)
}

// ------------------------------------------------------------------------------------------- conjunctions

/// The outcome of `kernel_filter_all`.
pub enum FilterAll {
    /// No eligible conjunct has a kernel (or the input is not a base table).
    NoKernel,
    /// The combined scan failed (a LIKE row outside the ASCII fast path, or the workers failed).
    Failed,
    /// The kept ids and the mask (over `which`) of the conjuncts the kernel handled.
    Done(Vec<u32>, Vec<bool>),
}

pub open spec fn wconj_true<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, conjs: Seq<&'a EPred>, which: Seq<usize>,
    x: int, id: u32) -> bool {
    conj_true(db, env, single_tuple(env.inputs@.len() as nat, k, id), view_pred(*conjs[which[x] as int]))
}

/// Every handled conjunct (`hm[x]`) is `True` on row `id` of input `k`.
pub open spec fn handled_true<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, conjs: Seq<&'a EPred>, which: Seq<usize>,
    hm: Seq<bool>, id: u32) -> bool {
    forall|x: int| 0 <= x < which.len() && hm[x] ==> #[trigger] wconj_true(db, env, k, conjs, which, x, id)
}

/// Every handled conjunct at a position `x >= i` whose LIKE flag `lk[x]` is `like` is `True` on row `id`.
pub open spec fn side_true<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, conjs: Seq<&'a EPred>, which: Seq<usize>,
    hm: Seq<bool>, lk: Seq<bool>, like: bool, i: int, id: u32) -> bool {
    forall|x: int| i <= x < which.len() && hm[x] && lk[x] == like ==> #[trigger] wconj_true(db, env, k, conjs, which, x, id)
}

/// An optional conjunction (`None`: the empty one) is `True` on row `id`.
pub open spec fn acc_true(acc: Option<Kern>, id: u32) -> bool {
    match acc {
        None => true,
        Some(kn) => kv(kn, id as int) == Truth::True,
    }
}

pub open spec fn acc_wf(acc: Option<Kern>, n: nat) -> bool {
    match acc {
        None => true,
        Some(kn) => kern_wf(kn, n),
    }
}

/// The kernel is the constant `True` (e.g. `IS NOT NULL` of a column that holds no NULL).
fn is_true_kern(k: &Kern) -> (r: bool)
    ensures r ==> forall|j: int| #[trigger] kv(*k, j) == Truth::True,
{
    match k {
        Kern::Leaf(Leaf::Const(Truth::True)) => true,
        _ => false,
    }
}

/// `kn AND acc` (`kn` alone for the empty conjunction), `kn` evaluated first; a constant `True` side is dropped, so
/// the scans see only the conjuncts that filter (their integer-range and mask fast paths stay exact).
fn and_acc(kn: Kern, acc: Option<Kern>, Ghost(n): Ghost<nat>) -> (r: Kern)
    requires kern_wf(kn, n), acc_wf(acc, n),
    ensures
        kern_wf(r, n),
        forall|id: u32| #[trigger] acc_true(Some(r), id) == (acc_true(Some(kn), id) && acc_true(acc, id)),
{
    match acc {
        None => kn,
        Some(b) => {
            if is_true_kern(&kn) {
                proof {
                    assert forall|id: u32| #[trigger] acc_true(Some(b), id) == (acc_true(Some(kn), id) && acc_true(acc, id)) by {
                        assert(kv(kn, id as int) == Truth::True);
                    }
                }
                b
            } else if is_true_kern(&b) {
                proof {
                    assert forall|id: u32| #[trigger] acc_true(Some(kn), id) == (acc_true(Some(kn), id) && acc_true(acc, id)) by {
                        assert(kv(b, id as int) == Truth::True);
                    }
                }
                kn
            } else {
                Kern::And(Box::new(kn), Box::new(b))
            }
        },
    }
}

proof fn lemma_side_set<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, conjs: Seq<&'a EPred>, which: Seq<usize>,
    hm0: Seq<bool>, lk0: Seq<bool>, i: int, l: bool, like: bool, id: u32)
    requires 0 <= i < which.len(), hm0.len() == which.len(), lk0.len() == which.len(),
    ensures
        side_true(db, env, k, conjs, which, hm0.update(i, true), lk0.update(i, l), like, i, id) ==
            ((l == like ==> wconj_true(db, env, k, conjs, which, i, id)) && side_true(db, env, k, conjs, which, hm0, lk0, like, i + 1, id)),
{
    let hm = hm0.update(i, true);
    let lk = lk0.update(i, l);
    if side_true(db, env, k, conjs, which, hm, lk, like, i, id) {
        assert(hm[i] && lk[i] == l);
        assert forall|x: int| i + 1 <= x < which.len() && hm0[x] && lk0[x] == like implies
            #[trigger] wconj_true(db, env, k, conjs, which, x, id) by {
            assert(hm[x] == hm0[x] && lk[x] == lk0[x]);
        }
    }
    if (l == like ==> wconj_true(db, env, k, conjs, which, i, id)) && side_true(db, env, k, conjs, which, hm0, lk0, like, i + 1, id) {
        assert forall|x: int| i <= x < which.len() && hm[x] && lk[x] == like implies
            #[trigger] wconj_true(db, env, k, conjs, which, x, id) by {
            if x > i {
                assert(hm[x] == hm0[x] && lk[x] == lk0[x]);
            }
        }
    }
}

proof fn lemma_side_skip<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, conjs: Seq<&'a EPred>, which: Seq<usize>,
    hm: Seq<bool>, lk: Seq<bool>, i: int, like: bool, id: u32)
    requires 0 <= i < which.len(), hm.len() == which.len(), lk.len() == which.len(), !hm[i],
    ensures
        side_true(db, env, k, conjs, which, hm, lk, like, i, id) == side_true(db, env, k, conjs, which, hm, lk, like, i + 1, id),
{
}

proof fn lemma_side_all<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, conjs: Seq<&'a EPred>, which: Seq<usize>,
    hm: Seq<bool>, lk: Seq<bool>, id: u32)
    requires hm.len() == which.len(), lk.len() == which.len(),
    ensures
        (side_true(db, env, k, conjs, which, hm, lk, false, 0, id) && side_true(db, env, k, conjs, which, hm, lk, true, 0, id))
            == handled_true(db, env, k, conjs, which, hm, id),
{
    if side_true(db, env, k, conjs, which, hm, lk, false, 0, id) && side_true(db, env, k, conjs, which, hm, lk, true, 0, id) {
        assert forall|x: int| 0 <= x < which.len() && hm[x] implies #[trigger] wconj_true(db, env, k, conjs, which, x, id) by {
            if lk[x] {} else {}
        }
    }
}

pub open spec fn pre_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, conjs: Seq<&'a EPred>, which: Seq<usize>,
    x: int, kn: Kern) -> bool {
    &&& kern_wf(kn, input_len(db, &env.inputs@[k]))
    &&& forall|id: u32| (id as int) < input_len(db, &env.inputs@[k]) ==>
            #[trigger] acc_true(Some(kn), id) == wconj_true(db, env, k, conjs, which, x, id)
}

/// The given kernels (one optional kernel per position of `which`): each at an eligible position, each exact.
pub open spec fn pre_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, conjs: Seq<&'a EPred>, which: Seq<usize>,
    elig: Seq<bool>, pre: Seq<Option<Kern>>) -> bool {
    &&& pre.len() == which.len()
    &&& forall|x: int| 0 <= x < pre.len() && (#[trigger] pre[x]) is Some ==>
            elig[x] && pre_exact(db, env, k, conjs, which, x, pre[x]->Some_0)
}

/// The conjunction kernel of the conjuncts `which[x]` with `elig[x]` that have a kernel (the given `pre[x]`, else a
/// compiled one; LIKE ones last), over the `n > 0` rows of base input `k`, with the mask `hm` of the handled positions
/// (`None`: no kernel, or an empty or non-base input).
pub fn kernel_conj<'a, 'b>(env: &Env<'a, 'b>, k: usize, conjs: &Vec<&'a EPred>, which: &Vec<usize>, elig: &Vec<bool>,
    pre: Vec<Option<Kern>>, Ghost(db): Ghost<Database>) -> (r: Option<(Kern, Vec<bool>)>)
    requires
        pre_ok(db, env, k as int, conjs@, which@, elig@, pre@),
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        elig@.len() == which@.len(),
        forall|x: int| 0 <= x < which@.len() ==> (#[trigger] which@[x] as int) < conjs@.len(),
    ensures
        r matches Some((kn, hm)) ==> {
            &&& hm@.len() == which@.len()
            &&& forall|x: int| 0 <= x < hm@.len() && #[trigger] hm@[x] ==> elig@[x]
            &&& input_len(db, &env.inputs@[k as int]) > 0
            &&& kern_wf(kn, input_len(db, &env.inputs@[k as int]))
            &&& forall|id: u32| (id as int) < input_len(db, &env.inputs@[k as int]) ==>
                    #[trigger] acc_true(Some(kn), id) == handled_true(db, env, k as int, conjs@, which@, hm@, id)
        },
{
    let nw = which.len();
    let t = match &env.inputs[k] {
        Input::Base(t) => *t,
        Input::Mat(_) => {
            return None;
        },
    };
    proof {
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(table_ok(env.tabs, db, t as int));
    }
    let n = env.tabs.rows[t];
    let mut hm: Vec<bool> = Vec::with_capacity(nw);
    let mut lk: Vec<bool> = Vec::with_capacity(nw);
    let mut x: usize = 0;
    while x < nw
        invariant x <= nw, hm@.len() == x, lk@.len() == x, forall|y: int| 0 <= y < x ==> !(#[trigger] hm@[y]),
        decreases nw - x,
    {
        hm.push(false);
        lk.push(false);
        x = x + 1;
    }
    if n == 0 {
        return None;
    }
    // Compile from the last position to the first, so each conjunction keeps the conjunct order.
    let ghost pre0 = pre@;
    let mut pre = pre;
    let mut ap: Option<Kern> = None;
    let mut al: Option<Kern> = None;
    let mut i: usize = nw;
    while i > 0
        invariant
            env_ok(env, db),
            k < env.inputs@.len(),
            env.inputs@[k as int] is Base,
            env.inputs@[k as int]->Base_0 == t,
            n == db.tables[t as int].len(),
            n > 0,
            nw == which@.len(),
            elig@.len() == nw,
            forall|y: int| 0 <= y < which@.len() ==> (#[trigger] which@[y] as int) < conjs@.len(),
            i <= nw,
            pre_ok(db, env, k as int, conjs@, which@, elig@, pre0),
            pre@.len() == i,
            forall|y: int| 0 <= y < i ==> #[trigger] pre@[y] == pre0[y],
            hm@.len() == nw,
            lk@.len() == nw,
            forall|y: int| 0 <= y < i ==> !(#[trigger] hm@[y]),
            forall|y: int| i <= y < nw && #[trigger] hm@[y] ==> elig@[y],
            acc_wf(ap, n as nat),
            acc_wf(al, n as nat),
            forall|id: u32| (id as int) < n ==>
                (#[trigger] acc_true(ap, id) == side_true(db, env, k as int, conjs@, which@, hm@, lk@, false, i as int, id)),
            forall|id: u32| (id as int) < n ==>
                (#[trigger] acc_true(al, id) == side_true(db, env, k as int, conjs@, which@, hm@, lk@, true, i as int, id)),
        decreases i,
    {
        i = i - 1;
        let ghost hm0 = hm@;
        let ghost lk0 = lk@;
        let ghost pre1 = pre@;
        let given_k: Option<Kern> = match pre.pop() {
            Some(g) => g,
            None => None,
        };
        proof {
            assert(pre1[i as int] == pre0[i as int]);
            assert(given_k == pre0[i as int]);
            assert forall|y: int| 0 <= y < i implies #[trigger] pre@[y] == pre0[y] by {
                assert(pre@[y] == pre1[y]);
            }
        }
        let kc = match given_k {
            Some(g) => {
                proof {
                    assert(pre0[i as int] is Some);
                    assert(elig@[i as int] && pre_exact(db, env, k as int, conjs@, which@, i as int, g));
                }
                Some(g)
            },
            None => if elig[i] {
                let c = compile(env, k, t, n, conjs[which[i]], Ghost(db));
                let ghost cg = c;
                proof {
                    match cg {
                        Some(kn) => {
                            assert forall|id: u32| (id as int) < n implies
                                #[trigger] acc_true(Some(kn), id) == wconj_true(db, env, k as int, conjs@, which@, i as int, id) by {
                                assert(pred_at(db, env, k as int, view_pred(*conjs@[which@[i as int] as int]), id)
                                    == Ok::<Truth, SqlError>(kv(kn, id as int)));
                            }
                        },
                        None => {},
                    }
                }
                c
            } else {
                None
            },
        };
        let ghost kcg = kc;
        proof {
            match kcg {
                Some(kn) => {
                    assert(elig@[i as int]);
                    assert(kern_wf(kn, n as nat));
                    assert(forall|id: u32| (id as int) < n ==>
                        #[trigger] acc_true(Some(kn), id) == wconj_true(db, env, k as int, conjs@, which@, i as int, id));
                },
                None => {},
            }
        }
        match kc {
            Some(kn) => {
                let like = !kern_par(&kn);
                hm.set(i, true);
                lk.set(i, like);
                proof {
                    assert(hm@ == hm0.update(i as int, true));
                    assert(lk@ == lk0.update(i as int, like));
                    assert forall|id: u32| (id as int) < n implies {
                        &&& side_true(db, env, k as int, conjs@, which@, hm@, lk@, true, i as int, id) ==
                            ((like ==> wconj_true(db, env, k as int, conjs@, which@, i as int, id))
                                && side_true(db, env, k as int, conjs@, which@, hm0, lk0, true, i + 1, id))
                        &&& #[trigger] side_true(db, env, k as int, conjs@, which@, hm@, lk@, false, i as int, id) ==
                            ((!like ==> wconj_true(db, env, k as int, conjs@, which@, i as int, id))
                                && side_true(db, env, k as int, conjs@, which@, hm0, lk0, false, i + 1, id))
                    } by {
                        lemma_side_set(db, env, k as int, conjs@, which@, hm0, lk0, i as int, like, true, id);
                        lemma_side_set(db, env, k as int, conjs@, which@, hm0, lk0, i as int, like, false, id);
                    }
                }
                if like {
                    al = Some(and_acc(kn, al, Ghost(n as nat)));
                } else {
                    ap = Some(and_acc(kn, ap, Ghost(n as nat)));
                }
            },
            None => {
                proof {
                    assert forall|id: u32| (id as int) < n implies {
                        &&& side_true(db, env, k as int, conjs@, which@, hm@, lk@, true, i as int, id) ==
                            side_true(db, env, k as int, conjs@, which@, hm@, lk@, true, i + 1, id)
                        &&& #[trigger] side_true(db, env, k as int, conjs@, which@, hm@, lk@, false, i as int, id) ==
                            side_true(db, env, k as int, conjs@, which@, hm@, lk@, false, i + 1, id)
                    } by {
                        lemma_side_skip(db, env, k as int, conjs@, which@, hm@, lk@, i as int, true, id);
                        lemma_side_skip(db, env, k as int, conjs@, which@, hm@, lk@, i as int, false, id);
                    }
                }
            },
        }
    }
    let kern = match ap {
        Some(a) => and_acc(a, al, Ghost(n as nat)),
        None => match al {
            Some(b) => b,
            None => {
                return None;
            },
        },
    };
    let ghost kg = kern;
    proof {
        assert forall|id: u32| (id as int) < n implies
            #[trigger] acc_true(Some(kg), id) == handled_true(db, env, k as int, conjs@, which@, hm@, id) by {
            lemma_side_all(db, env, k as int, conjs@, which@, hm@, lk@, id);
            assert(acc_true(Some(kg), id) == (acc_true(ap, id) && acc_true(al, id)));
        }
    }
    Some((kern, hm))
}

/// `kernel_filter_pre` without given kernels.
pub fn kernel_filter_all<'a, 'b>(env: &Env<'a, 'b>, k: usize, conjs: &Vec<&'a EPred>, which: &Vec<usize>, elig: &Vec<bool>,
    cands: Option<&Vec<u32>>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: FilterAll)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        1 <= workers <= MAX_WORKERS,
        elig@.len() == which@.len(),
        forall|x: int| 0 <= x < which@.len() ==> (#[trigger] which@[x] as int) < conjs@.len(),
        cands matches Some(c) ==> {
            &&& forall|i: int, j: int| 0 <= i < j < c@.len() ==> c@[i] < c@[j]
            &&& forall|i: int| 0 <= i < c@.len() ==> (#[trigger] c@[i] as int) < input_len(db, &env.inputs@[k as int])
        },
    ensures
        r matches FilterAll::Done(ids, hm) ==> {
            &&& hm@.len() == which@.len()
            &&& forall|x: int| 0 <= x < hm@.len() && #[trigger] hm@[x] ==> elig@[x]
            &&& forall|i: int, j: int| 0 <= i < j < ids@.len() ==> ids@[i] < ids@[j]
            &&& forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < input_len(db, &env.inputs@[k as int])
            &&& cands matches Some(c) ==> forall|i: int| 0 <= i < ids@.len() ==> c@.contains(#[trigger] ids@[i])
            &&& forall|id: u32|
                #![trigger ids@.contains(id)]
                (id as int) < input_len(db, &env.inputs@[k as int]) && (cands is None || cands->Some_0@.contains(id)) ==>
                    (ids@.contains(id) <==> handled_true(db, env, k as int, conjs@, which@, hm@, id))
        },
{
    let nw = which.len();
    let mut pre: Vec<Option<Kern>> = Vec::with_capacity(nw);
    let mut x: usize = 0;
    while x < nw
        invariant x <= nw, pre@.len() == x, forall|y: int| 0 <= y < x ==> (#[trigger] pre@[y]) is None,
        decreases nw - x,
    {
        pre.push(None);
        x = x + 1;
    }
    kernel_filter_pre(env, k, conjs, which, elig, pre, cands, workers, dispatch, Ghost(db))
}

/// The ids (strictly increasing) of the rows of base input `k` (within `cands` when given) on which every
/// conjunct `which[x]` with `elig[x]` that has a kernel (the given `pre[x]`, else a compiled one) is `True`: the
/// kernels of these conjuncts are combined into one conjunction (LIKE ones last) and the input is scanned once. `hm`
/// marks the handled positions of `which`.
pub fn kernel_filter_pre<'a, 'b>(env: &Env<'a, 'b>, k: usize, conjs: &Vec<&'a EPred>, which: &Vec<usize>, elig: &Vec<bool>,
    pre: Vec<Option<Kern>>, cands: Option<&Vec<u32>>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: FilterAll)
    requires
        pre_ok(db, env, k as int, conjs@, which@, elig@, pre@),
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        1 <= workers <= MAX_WORKERS,
        elig@.len() == which@.len(),
        forall|x: int| 0 <= x < which@.len() ==> (#[trigger] which@[x] as int) < conjs@.len(),
        cands matches Some(c) ==> {
            &&& forall|i: int, j: int| 0 <= i < j < c@.len() ==> c@[i] < c@[j]
            &&& forall|i: int| 0 <= i < c@.len() ==> (#[trigger] c@[i] as int) < input_len(db, &env.inputs@[k as int])
        },
    ensures
        r matches FilterAll::Done(ids, hm) ==> {
            &&& hm@.len() == which@.len()
            &&& forall|x: int| 0 <= x < hm@.len() && #[trigger] hm@[x] ==> elig@[x]
            &&& forall|i: int, j: int| 0 <= i < j < ids@.len() ==> ids@[i] < ids@[j]
            &&& forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < input_len(db, &env.inputs@[k as int])
            &&& cands matches Some(c) ==> forall|i: int| 0 <= i < ids@.len() ==> c@.contains(#[trigger] ids@[i])
            &&& forall|id: u32|
                #![trigger ids@.contains(id)]
                (id as int) < input_len(db, &env.inputs@[k as int]) && (cands is None || cands->Some_0@.contains(id)) ==>
                    (ids@.contains(id) <==> handled_true(db, env, k as int, conjs@, which@, hm@, id))
        },
{
    let nw = which.len();
    let mut given = false;
    let mut x: usize = 0;
    while x < nw
        invariant x <= nw, pre@.len() == nw,
        decreases nw - x,
    {
        match &pre[x] {
            Some(_) => { given = true; },
            None => {},
        }
        x = x + 1;
    }
    // On one worker the per-conjunct scans (specialized single-comparison passes over the survivors) are faster
    // (unless some kernel is given: the per-conjunct scans have none for it).
    if workers == 0 && !given {
        return FilterAll::Failed;
    }
    let t = match &env.inputs[k] {
        Input::Base(t) => *t,
        Input::Mat(_) => {
            return FilterAll::NoKernel;
        },
    };
    proof {
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(table_ok(env.tabs, db, t as int));
    }
    let n = env.tabs.rows[t];
    if n == 0 {
        let mut hm: Vec<bool> = Vec::with_capacity(nw);
        let mut x: usize = 0;
        while x < nw
            invariant x <= nw, hm@.len() == x, forall|y: int| 0 <= y < x ==> !(#[trigger] hm@[y]),
            decreases nw - x,
        {
            hm.push(false);
            x = x + 1;
        }
        let e: Vec<u32> = Vec::new();
        return FilterAll::Done(e, hm);
    }
    let (kern, hm) = match kernel_conj(env, k, conjs, which, elig, pre, Ghost(db)) {
        Some(o) => o,
        None => {
            return FilterAll::NoKernel;
        },
    };
    let ghost kg = kern;
    let ghost src = src_of(cands, n as nat);
    proof {
        lemma_rng_ids(n as int);
        assert(ids_below(src, n as nat));
    }
    let ids = match run_scan(kern, n, cands, workers, dispatch) {
        Some(v) => v,
        None => {
            return FilterAll::Failed;
        },
    };
    proof {
        lemma_filt_props(kg, src);
        assert(incr(src));
        assert forall|i: int| 0 <= i < ids@.len() implies (#[trigger] ids@[i] as int) < input_len(db, &env.inputs@[k as int]) by {
            assert(src.contains(ids@[i]));
            let w = choose|w: int| 0 <= w < src.len() && src[w] == ids@[i];
        }
        assert forall|id: u32|
            (id as int) < input_len(db, &env.inputs@[k as int]) && (cands is None || cands->Some_0@.contains(id)) implies
                (ids@.contains(id) <==> handled_true(db, env, k as int, conjs@, which@, hm@, id)) by {
            assert(src.contains(id));
            assert(acc_true(Some(kg), id) == handled_true(db, env, k as int, conjs@, which@, hm@, id));
        }
    }
    FilterAll::Done(ids, hm)
}


// ------------------------------------------------------------------------------------------- kernels as row tests

/// `!has_like(k)`: the kernel evaluates on every row without failing.
pub fn kern_plain(k: &Kern) -> (r: bool)
    ensures r == !has_like(*k),
{
    kern_par(k)
}

/// The kernel is `True` on row `j` (`no_unwind`: usable in worker bodies, e.g. as a candidate test in join probes).
pub fn kern_true(k: &Kern, j: usize, Ghost(n): Ghost<nat>) -> (r: bool)
    requires kern_wf(*k, n), j < n, !has_like(*k),
    ensures r == (kv(*k, j as int) == Truth::True),
    no_unwind
{
    match keval(k, j, Ghost(n)) {
        Truth::True => true,
        _ => false,
    }
}

/// The 32-bit integer column of the kernel's first leaf, if it has one (the column a probe can load ahead).
pub fn kern_col32(k: &Kern, Ghost(n): Ghost<nat>) -> (r: Option<&'static [i32]>)
    requires kern_wf(*k, n),
    ensures r matches Some(c) ==> c@.len() == n,
    decreases k,
    no_unwind
{
    match k {
        Kern::Leaf(Leaf::IntK { col: NCol::I32(v), .. }) => Some(*v),
        Kern::Leaf(Leaf::IntCC { x: NCol::I32(v), .. }) => Some(*v),
        Kern::Leaf(Leaf::Bits { col: NCol::I32(v), .. }) => Some(*v),
        Kern::Leaf(_) => None,
        Kern::And(a, _) => kern_col32(a, Ghost(n)),
        Kern::Or(a, _) => kern_col32(a, Ghost(n)),
        Kern::Not(a) => kern_col32(a, Ghost(n)),
    }
}

/// The second 32-bit integer column of the kernel's first leaf (after the one `kern_col32` gives), when that leaf is
/// a comparison of two 32-bit columns (both are read on every row the kernel tests).
pub fn kern_col32_2(k: &Kern, Ghost(n): Ghost<nat>) -> (r: Option<&'static [i32]>)
    requires kern_wf(*k, n),
    ensures r matches Some(c) ==> c@.len() == n,
    decreases k,
    no_unwind
{
    match k {
        Kern::Leaf(Leaf::IntCC { y: NCol::I32(v), .. }) => Some(*v),
        Kern::Leaf(_) => None,
        Kern::And(a, _) => kern_col32_2(a, Ghost(n)),
        Kern::Or(a, _) => kern_col32_2(a, Ghost(n)),
        Kern::Not(a) => kern_col32_2(a, Ghost(n)),
    }
}

/// The rows `0 .. n` on which the kernel is `True`, increasing (one scan, on up to `workers` tasks).
pub fn kern_rows(kern: Kern, n: usize, workers: usize, dispatch: &mut Dispatch) -> (r: Option<Vec<u32>>)
    requires
        kern_wf(kern, n as nat),
        n < NULL_ID,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(ids) ==> {
            &&& forall|i: int, j: int| 0 <= i < j < ids@.len() ==> ids@[i] < ids@[j]
            &&& forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < n
            &&& forall|id: u32| #![trigger ids@.contains(id)]
                    (id as int) < n ==> (ids@.contains(id) <==> kv(kern, id as int) == Truth::True)
        },
{
    let ghost kg = kern;
    let ghost src = rng(0, n as int);
    proof {
        lemma_rng_ids(n as int);
        assert(src_of(None, n as nat) == src);
        assert(ids_below(src, n as nat));
    }
    let ids = run_scan(kern, n, None, workers, dispatch)?;
    proof {
        lemma_filt_props(kg, src);
        assert forall|i: int| 0 <= i < ids@.len() implies (#[trigger] ids@[i] as int) < n by {
            assert(src.contains(ids@[i]));
        }
        assert forall|id: u32| (id as int) < n implies (ids@.contains(id) <==> kv(kg, id as int) == Truth::True) by {
            assert(src.contains(id));
        }
    }
    Some(ids)
}

/// Estimated number of the rows `0 .. n` on which the kernel is `True`, from a strided sample of at most 4096 rows
/// (a planning heuristic; a LIKE row outside the fast path counts as kept).
pub fn kern_sample(k: &Kern, n: usize) -> (r: u64)
    requires kern_wf(*k, n as nat),
{
    if n == 0 {
        return 0;
    }
    let step: usize = if n > 4096 { n / 4096 } else { 1 };
    let mut seen: u64 = 0;
    let mut hits: u64 = 0;
    let mut j: usize = 0;
    while j < n && seen < 4096
        invariant kern_wf(*k, n as nat), step >= 1, seen <= 4096, hits <= seen,
        decreases n - j,
    {
        let t = keval_s(k, j, Ghost(n as nat));
        let hit = match t {
            Some(Truth::True) => true,
            Some(_) => false,
            None => true,
        };
        if hit {
            hits = hits + 1;
        }
        seen = seen + 1;
        if n - j <= step {
            break;
        }
        j = j + step;
    }
    let nn = n as u64;
    if seen == 0 || nn > 0x1_0000_0000_0000 {
        return nn;
    }
    proof {
        assert(hits * nn <= 4096 * 0x1_0000_0000_0000) by (nonlinear_arith) requires hits <= 4096, nn <= 0x1_0000_0000_0000;
    }
    (hits * nn) / seen
}


// ------------------------------------------------------------------------------------------- comparisons with planned constants

/// The candidates `c` (increasing rows of the block's one input `k == 0`) on which conjunct `j`, planned as a
/// comparison of a column of that input with a precomputed constant (`subquery_conjunct_plans::SubEntry::CmpConst`, e.g. an
/// uncorrelated scalar subquery), is `True`: one kernel scan of the candidate list on up to `workers` tasks
/// (`None`: another plan, operand or column type).
#[verifier::spinoff_prover]
pub fn cmpc_filter<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &crate::agent::planning::subquery_conjunct_plans::Subs<'a>, j: usize, k: usize,
    len: usize, c: &Vec<u32>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Vec<u32>>)
    requires
        env_ok(env, db),
        crate::agent::planning::subquery_conjunct_plans::subs_ok(db, env, conjs@, subs),
        j < conjs@.len(),
        env.inputs@.len() == 1,
        k == 0,
        len == input_len(db, &env.inputs@[0]),
        forall|i: int| 0 <= i < c@.len() ==> (#[trigger] c@[i] as int) < len,
        incr(c@),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(c2) ==> incr(c2@) && forall|id: u32| #[trigger] c2@.contains(id) <==> (c@.contains(id)
            && conj_true(db, env, single_tuple(1, 0, id), view_pred(*conjs@[j as int]))),
{
    let (op, e, cv, flp) = match &subs.entries[j] {
        crate::agent::planning::subquery_conjunct_plans::SubEntry::CmpConst { op, e, c, flip } => (*op, *e, *c, *flip),
        _ => { return None; },
    };
    let t = match &env.inputs[k] {
        Input::Base(t) => *t,
        _ => { return None; },
    };
    if len == 0 {
        return None;
    }
    let (i, ci) = col_of(env, k, e)?;
    proof {
        assert(input_wf(db, &env.inputs@[k as int]));
        lemma_input_len_bound_k(db, env, k as int);
        lemma_col_cell(db, env, k as int, t as int, i as int, ci as int, 0);
        assert(table_ok(env.tabs, db, t as int));
    }
    let s = &env.tabs.cols[t][ci];
    proof {
        assert(tcol_wf(*s, len as int));
        lemma_tcol_len(*s, len as int);
    }
    let fop = if flp { flip(op) } else { op };
    let l = leaf_const(fop, s, cv, len)?;
    let kern = Kern::Leaf(l);
    let r = run_scan(kern, len, Some(c), workers, dispatch)?;
    proof {
        let p = view_pred(*conjs@[j as int]);
        crate::agent::planning::subquery_conjunct_plans::lemma_cmpc_plan(db, env, conjs@, subs, j as int, op, e, cv, flp);
        lemma_filt_props(kern, c@);
        assert forall|id: u32| #[trigger] r@.contains(id) <==> (c@.contains(id) && conj_true(db, env, single_tuple(1, 0, id), p)) by {
            if c@.contains(id) {
                let st = single_tuple(1, 0, id);
                let w = choose|w: int| 0 <= w < c@.len() && c@[w] == id;
                assert((id as int) < len);
                assert(full_tuple(db, env.inputs@, st)) by {
                    assert forall|k2: int| 0 <= k2 < env.inputs@.len() implies #[trigger] st[k2] < input_len(db, &env.inputs@[k2]) by {
                        assert(k2 == 0);
                    }
                    lemma_single_ok(db, env, 0, id);
                }
                assert(crate::agent::planning::subquery_conjunct_plans::cmp_const_ok(db, env_row(db, env, st), p, op, *e, cv, flp));
                reveal(crate::agent::planning::subquery_conjunct_plans::cmp_const_ok);
                lemma_col_cell(db, env, k as int, t as int, i as int, ci as int, id);
                let x = tcol_value(*s, id as int);
                assert(view_expr(*e) == Expr::Col(i as nat));
                assert(eval_expr(db, env_row(db, env, st), view_expr(*e)) == Ok::<Val, SqlError>(x));
                assert(cmp_truth(fop, x, cv@) == Ok::<Truth, SqlError>(lv(l, id as int)));
                if flp {
                    lemma_cmp_truth_flip(op, fop, cv@, x);
                }
                assert(eval_pred(db, env_row(db, env, st), p) == Ok::<Truth, SqlError>(lv(l, id as int)));
                assert(kv(kern, id as int) == lv(l, id as int));
            }
        }
    }
    Some(r)
}

proof fn lemma_input_len_bound_k<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int)
    requires env_ok(env, db), 0 <= k < env.inputs@.len(),
    ensures input_len(db, &env.inputs@[k]) < NULL_ID,
{
    crate::agent::relations::tuple_lists::lemma_input_len_bound(db, env, k);
}

} // verus!
