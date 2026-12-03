//! The staged gather of a block's candidates (`gather_staged`): instead of following one candidate through all its
//! tests, each stage runs one test over the whole candidate list and keeps the survivors, so the random reads of a
//! stage (one per candidate, independent of each other) overlap in the memory system. The cheap tests on the
//! candidate's own row come first, so the key map's table (a random read into a structure that may be far larger
//! than the caches) is probed only for rows that pass them:
//! 1. `stage_qty_any`: `l_quantity` inside the window of some branch (`qa`);
//! 2. `stage_ship`: the ship instruction and mode (`qs`);
//! 3. `stage_code_batched`: the branch code of the candidate's part key from the key map (0: no qualifying part) and
//!    the quantity window of a branch of the code (`qq`), in two passes so that the table reads of all candidates
//!    are in flight together;
//! 4. the volume of every survivor, which qualifies, is added to the accumulator.
//! When the key map's tables are cache-resident (`KeyMap::code_first`), or the block's candidates are sparse (at most
//! one per 8 rows: each candidate would read its row's quantity and ship columns at a random place), a table probe
//! costs less than those reads, so stage 3 runs first (then stage 2). Dense candidates (a saturated filter, or a
//! stretch of qualifying rows) stream their columns, so the row's own tests come first.
//! A dropped candidate does not qualify, so the survivors' totals are the candidates' (`lemma_tlist_filter`). The
//! lists live in two `u32` offset buffers used alternately (`sel_matches`).
use vstd::prelude::*;
use crate::spec::ast::Literal;
use crate::spec::numeric::abs;
use crate::gendb_entry::stores::StoresView;
use crate::agent::tables::*;
use crate::agent::line::*;
use crate::agent::cols::*;
use crate::agent::bind::*;
use crate::agent::keymap::*;
use crate::agent::scan::*;
use crate::agent::common::selection::*;

verus! {

/// The candidate's quantity lies in the window of some branch.
pub open spec fn qa(sv: StoresView, ps: Seq<Literal>) -> spec_fn(int) -> bool {
    |l: int| qcond(sv, ps, 0, l) || qcond(sv, ps, 1, l) || qcond(sv, ps, 2, l)
}

/// Some branch holds on the candidate's part and its quantity.
pub open spec fn qq(sv: StoresView, ps: Seq<Literal>) -> spec_fn(int) -> bool {
    |l: int| (lb(sv, ps, 0, l) && qcond(sv, ps, 0, l)) || (lb(sv, ps, 1, l) && qcond(sv, ps, 1, l))
        || (lb(sv, ps, 2, l) && qcond(sv, ps, 2, l))
}

/// The candidate's ship instruction and mode.
pub open spec fn qs(sv: StoresView) -> spec_fn(int) -> bool { |l: int| ship_ok(sv, l) }

/// The rows of a list are rows of the table.
pub open spec fn rows_in(s: Seq<int>, n: int) -> bool { forall|i: int| 0 <= i < s.len() ==> 0 <= #[trigger] s[i] < n }

/// A filtered list keeps rows of the table that satisfy the filter.
pub proof fn lemma_filter_in(s: Seq<int>, q: spec_fn(int) -> bool, n: int)
    requires rows_in(s, n),
    ensures rows_in(seq_filter(s, q), n), forall|i: int| 0 <= i < seq_filter(s, q).len() ==> q(#[trigger] seq_filter(s, q)[i]),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies 0 <= #[trigger] d[i] < n by { assert(d[i] == s[i]); }
        lemma_filter_in(d, q, n);
        let f = seq_filter(d, q);
        if q(s.last()) {
            assert forall|i: int| 0 <= i < f.push(s.last()).len() implies 0 <= #[trigger] f.push(s.last())[i] < n && q(f.push(s.last())[i]) by {
                if i < f.len() { assert(f.push(s.last())[i] == f[i]); }
            }
        }
    }
}

/// Dropping rows that do not qualify keeps the totals of a list.
pub proof fn lemma_tlist_filter(sv: StoresView, ps: Seq<Literal>, s: Seq<int>, q: spec_fn(int) -> bool)
    requires forall|i: int| 0 <= i < s.len() && !q(#[trigger] s[i]) ==> !qual(sv, ps, s[i]),
    ensures tlist(sv, ps, seq_filter(s, q)) == tlist(sv, ps, s),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() && !q(#[trigger] d[i]) implies !qual(sv, ps, d[i]) by { assert(d[i] == s[i]); }
        lemma_tlist_filter(sv, ps, d, q);
        let x = s.last();
        assert(s == d.push(x)) by { assert(s =~= d.push(x)); }
        lemma_tlist_push(sv, ps, d, x);
        if q(x) {
            lemma_seq_filter_push(d, x, q);
            lemma_tlist_push(sv, ps, seq_filter(d, q), x);
        } else {
            lemma_seq_filter_push(d, x, q);
            assert(!qual(sv, ps, x));
            assert(tot1(sv, ps, x) == tot_zero());
            assert(tot_plus(tlist(sv, ps, d), tot_zero()) == tlist(sv, ps, d));
        }
    }
}

/// One more element of a prefix, filtered.
proof fn lemma_take_filter(s: Seq<int>, i: int, q: spec_fn(int) -> bool)
    requires 0 <= i < s.len(),
    ensures seq_filter(s.take(i + 1), q) == if q(s[i]) { seq_filter(s.take(i), q).push(s[i]) } else { seq_filter(s.take(i), q) },
{
    lemma_take_step(s, i);
    lemma_seq_filter_push(s.take(i), s[i], q);
}

/// The quantity windows that hold `qv`: bit `k` for branch `k` (0/1 comparisons combined without a branch).
#[inline(always)]
fn win_bits(x: &Bind, qv: i128) -> (w: u8)
    ensures
        (w & 1u8 != 0u8) == (x.lo0 <= qv && qv <= x.hi0),
        (w & 2u8 != 0u8) == (x.lo1 <= qv && qv <= x.hi1),
        (w & 4u8 != 0u8) == (x.lo2 <= qv && qv <= x.hi2),
        w <= 7u8,
    no_unwind
{
    let a0: u8 = if x.lo0 <= qv { 1 } else { 0 };
    let b0: u8 = if qv <= x.hi0 { 1 } else { 0 };
    let a1: u8 = if x.lo1 <= qv { 2 } else { 0 };
    let b1: u8 = if qv <= x.hi1 { 2 } else { 0 };
    let a2: u8 = if x.lo2 <= qv { 4 } else { 0 };
    let b2: u8 = if qv <= x.hi2 { 4 } else { 0 };
    let w = (a0 & b0) | (a1 & b1) | (a2 & b2);
    proof {
        assert((a0 == 0u8 || a0 == 1u8) && (b0 == 0u8 || b0 == 1u8) && (a1 == 0u8 || a1 == 2u8) && (b1 == 0u8 || b1 == 2u8)
            && (a2 == 0u8 || a2 == 4u8) && (b2 == 0u8 || b2 == 4u8) ==> {
            &&& (((a0 & b0) | (a1 & b1) | (a2 & b2)) & 1u8 != 0u8) == (a0 == 1u8 && b0 == 1u8)
            &&& (((a0 & b0) | (a1 & b1) | (a2 & b2)) & 2u8 != 0u8) == (a1 == 2u8 && b1 == 2u8)
            &&& (((a0 & b0) | (a1 & b1) | (a2 & b2)) & 4u8 != 0u8) == (a2 == 4u8 && b2 == 4u8)
            &&& ((a0 & b0) | (a1 & b1) | (a2 & b2)) <= 7u8
        }) by (bit_vector);
    }
    w
}

// ------------------------------------------------------------------------------------------------ stages

/// Stage 1: the candidates whose quantity lies in the window of some branch.
fn stage_qty_any(c: &ScanCols, x: &Bind, b: usize, k: usize, src: &Vec<u32>, dst: &mut Vec<u32>,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(s): Ghost<Seq<int>>) -> (k2: usize)
    requires
        line_cols_ok(c.line, sv), bind_ok(*x, ps),
        sel_matches(src@, k as int, b as int, s), rows_in(s, c.line.nl as int), k <= src@.len(), old(dst)@.len() == src@.len(),
    ensures
        final(dst)@.len() == src@.len(),
        sel_matches(final(dst)@, k2 as int, b as int, seq_filter(s, qa(sv, ps))),
    no_unwind
{
    let ghost q = qa(sv, ps);
    let mut k2: usize = 0;
    let mut i: usize = 0;
    proof { assert(s.take(0) =~= Seq::<int>::empty()); }
    while i < k
        invariant
            line_cols_ok(c.line, sv), bind_ok(*x, ps), q == qa(sv, ps),
            sel_matches(src@, k as int, b as int, s), rows_in(s, c.line.nl as int), k <= src@.len(),
            dst@.len() == src@.len(), i <= k, k2 <= i,
            sel_matches(dst@, k2 as int, b as int, seq_filter(s.take(i as int), q)),
        decreases k - i,
    {
        let off = src[i];
        let l = b + off as usize;
        proof { assert(l as int == s[i as int]); }
        let qv = c.line.qty[l];
        let wb = win_bits(x, qv);
        let keep = wb != 0u8;
        proof {
            assert(wb <= 7u8 ==> ((wb != 0u8) == (wb & 1u8 != 0u8 || wb & 2u8 != 0u8 || wb & 4u8 != 0u8))) by (bit_vector);
        }
        proof {
            assert(keep == q(l as int));
            lemma_take_filter(s, i as int, q);
            lemma_sel_write(dst@, k2 as int, b as int, seq_filter(s.take(i as int), q), off, keep);
        }
        dst[k2] = off;
        if keep {
            k2 = k2 + 1;
        }
        i = i + 1;
    }
    proof { assert(s.take(k as int) =~= s); }
    k2
}

/// Stage 2: the candidates shipped by air and delivered in person.
fn stage_ship(c: &ScanCols, b: usize, k: usize, src: &Vec<u32>, dst: &mut Vec<u32>,
    Ghost(sv): Ghost<StoresView>, Ghost(s): Ghost<Seq<int>>) -> (k4: usize)
    requires
        line_cols_ok(c.line, sv),
        sel_matches(src@, k as int, b as int, s), rows_in(s, c.line.nl as int), k <= src@.len(), old(dst)@.len() == src@.len(),
    ensures
        final(dst)@.len() == src@.len(),
        sel_matches(final(dst)@, k4 as int, b as int, seq_filter(s, qs(sv))),
    no_unwind
{
    let ghost q = qs(sv);
    let mut k4: usize = 0;
    let mut i: usize = 0;
    proof { assert(s.take(0) =~= Seq::<int>::empty()); }
    while i < k
        invariant
            line_cols_ok(c.line, sv), q == qs(sv),
            sel_matches(src@, k as int, b as int, s), rows_in(s, c.line.nl as int), k <= src@.len(),
            dst@.len() == src@.len(), i <= k, k4 <= i,
            sel_matches(dst@, k4 as int, b as int, seq_filter(s.take(i as int), q)),
        decreases k - i,
    {
        let off = src[i];
        let l = b + off as usize;
        proof { assert(l as int == s[i as int]); }
        let keep = ship_at(&c.line, l, Ghost(sv));
        proof {
            lemma_take_filter(s, i as int, q);
            lemma_sel_write(dst@, k4 as int, b as int, seq_filter(s.take(i as int), q), off, keep);
        }
        dst[k4] = off;
        if keep {
            k4 = k4 + 1;
        }
        i = i + 1;
    }
    proof { assert(s.take(k as int) =~= s); }
    k4
}

/// Stage 3: the candidates whose part satisfies a branch whose quantity window holds their quantity (the branch
/// code of the part key from the key map).
fn stage_code(c: &ScanCols, x: &Bind, km: &KeyMap, b: usize, k: usize, src: &Vec<u32>, dst: &mut Vec<u32>,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(s): Ghost<Seq<int>>) -> (k3: usize)
    requires
        line_cols_ok(c.line, sv), keymap_ok(*km, sv, ps), model_ok(sv), bind_ok(*x, ps),
        sel_matches(src@, k as int, b as int, s), rows_in(s, c.line.nl as int), k <= src@.len(),
        old(dst)@.len() == src@.len(),
    ensures
        final(dst)@.len() == src@.len(),
        sel_matches(final(dst)@, k3 as int, b as int, seq_filter(s, qq(sv, ps))),
    no_unwind
{
    let ghost q = qq(sv, ps);
    let mut k3: usize = 0;
    let mut i: usize = 0;
    proof { assert(s.take(0) =~= Seq::<int>::empty()); }
    while i < k
        invariant
            line_cols_ok(c.line, sv), keymap_ok(*km, sv, ps), model_ok(sv), bind_ok(*x, ps), q == qq(sv, ps),
            sel_matches(src@, k as int, b as int, s), rows_in(s, c.line.nl as int), k <= src@.len(),
            dst@.len() == src@.len(), i <= k, k3 <= i,
            sel_matches(dst@, k3 as int, b as int, seq_filter(s.take(i as int), q)),
        decreases k - i,
    {
        let off = src[i];
        let l = b + off as usize;
        proof { assert(l as int == s[i as int]); }
        let key = c.line.pkey[l];
        let tag = key_code(km, key, Ghost(sv), Ghost(ps));
        let qv = c.line.qty[l];
        let wb = win_bits(x, qv);
        let keep = tag & wb != 0u8;
        proof {
            assert(wb <= 7u8 ==> ((tag & wb != 0u8) == ((tag & 1u8 != 0u8 && wb & 1u8 != 0u8)
                || (tag & 2u8 != 0u8 && wb & 2u8 != 0u8) || (tag & 4u8 != 0u8 && wb & 4u8 != 0u8)))) by (bit_vector);
        }
        proof {
            let li = l as int;
            lemma_probe(sv, ps, *km, li);
            assert(kbit(sv, ps, 0, key as int) == lb(sv, ps, 0, li));
            assert(kbit(sv, ps, 1, key as int) == lb(sv, ps, 1, li));
            assert(kbit(sv, ps, 2, key as int) == lb(sv, ps, 2, li));
            if tag != 0u8 {
                lemma_code3(kbit(sv, ps, 0, key as int), kbit(sv, ps, 1, key as int), kbit(sv, ps, 2, key as int));
            } else {
                assert(tag & 1u8 == 0u8 && tag & 2u8 == 0u8 && tag & 4u8 == 0u8) by (bit_vector) requires tag == 0u8;
            }
            assert(keep == q(li));
            lemma_take_filter(s, i as int, q);
            lemma_sel_write(dst@, k3 as int, b as int, seq_filter(s.take(i as int), q), off, keep);
        }
        dst[k3] = off;
        if keep {
            k3 = k3 + 1;
        }
        i = i + 1;
    }
    proof { assert(s.take(k as int) =~= s); }
    k3
}

/// Candidates per round of `stage_code_batched`: their home slots (one cache line each) stay cached between the
/// round's two passes.
pub const ROUND: usize = 512;

/// Stage 3 for tables beyond the caches (`stage_code` in two passes per round of `ROUND` candidates): first the home
/// slot of every candidate's key is read into `first` (independent reads, so the memory system overlaps their
/// misses), then each candidate whose home slot is occupied is looked up (its slot is now cached).
fn stage_code_batched(c: &ScanCols, x: &Bind, km: &KeyMap, b: usize, k: usize, src: &Vec<u32>, dst: &mut Vec<u32>,
    first: &mut Vec<u8>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(s): Ghost<Seq<int>>)
    -> (k3: usize)
    requires
        line_cols_ok(c.line, sv), keymap_ok(*km, sv, ps), model_ok(sv), bind_ok(*x, ps),
        sel_matches(src@, k as int, b as int, s), rows_in(s, c.line.nl as int), k <= src@.len(),
        old(dst)@.len() == src@.len(), old(first)@.len() == src@.len(),
    ensures
        final(dst)@.len() == src@.len(), final(first)@.len() == src@.len(),
        sel_matches(final(dst)@, k3 as int, b as int, seq_filter(s, qq(sv, ps))),
    no_unwind
{
    let ghost q = qq(sv, ps);
    let mut k3: usize = 0;
    let mut i: usize = 0;
    proof { assert(s.take(0) =~= Seq::<int>::empty()); }
    while i < k
        invariant
            line_cols_ok(c.line, sv), keymap_ok(*km, sv, ps), model_ok(sv), bind_ok(*x, ps), q == qq(sv, ps),
            sel_matches(src@, k as int, b as int, s), rows_in(s, c.line.nl as int), k <= src@.len(),
            dst@.len() == src@.len(), first@.len() == src@.len(), i <= k, k3 <= i,
            sel_matches(dst@, k3 as int, b as int, seq_filter(s.take(i as int), q)),
        decreases k - i,
    {
        let r_end = if k - i > ROUND { i + ROUND } else { k };
        // pass 1: the home slots of the round's keys
        let mut j: usize = i;
        while j < r_end
            invariant
                line_cols_ok(c.line, sv), keymap_ok(*km, sv, ps),
                sel_matches(src@, k as int, b as int, s), rows_in(s, c.line.nl as int), k <= src@.len(),
                first@.len() == src@.len(), dst@.len() == src@.len(), i <= j <= r_end, r_end <= k,
                forall|u: int| i <= u < j ==> #[trigger] first@[u] == 0u8 ==> !qkey(sv, ps, l_pkey(sv)[s[u]]),
            decreases r_end - j,
        {
            let l = b + src[j] as usize;
            proof { assert(l as int == s[j as int]); }
            let t = home_tag(km, c.line.pkey[l], Ghost(sv), Ghost(ps));
            first[j] = t;
            j = j + 1;
        }
        // pass 2: the codes and quantity windows
        while i < r_end
            invariant
                line_cols_ok(c.line, sv), keymap_ok(*km, sv, ps), model_ok(sv), bind_ok(*x, ps), q == qq(sv, ps),
                sel_matches(src@, k as int, b as int, s), rows_in(s, c.line.nl as int), k <= src@.len(),
                dst@.len() == src@.len(), first@.len() == src@.len(), i <= r_end, r_end <= k, k3 <= i,
                forall|u: int| i <= u < r_end ==> #[trigger] first@[u] == 0u8 ==> !qkey(sv, ps, l_pkey(sv)[s[u]]),
                sel_matches(dst@, k3 as int, b as int, seq_filter(s.take(i as int), q)),
            decreases r_end - i,
        {
            let off = src[i];
            let l = b + off as usize;
            proof { assert(l as int == s[i as int]); }
            let key = c.line.pkey[l];
            let tag = if first[i] == 0u8 { 0u8 } else { key_code(km, key, Ghost(sv), Ghost(ps)) };
            let qv = c.line.qty[l];
            let wb = win_bits(x, qv);
            let keep = tag & wb != 0u8;
            proof {
                assert(wb <= 7u8 ==> ((tag & wb != 0u8) == ((tag & 1u8 != 0u8 && wb & 1u8 != 0u8)
                    || (tag & 2u8 != 0u8 && wb & 2u8 != 0u8) || (tag & 4u8 != 0u8 && wb & 4u8 != 0u8)))) by (bit_vector);
            }
            proof {
                let li = l as int;
                lemma_probe(sv, ps, *km, li);
                assert(kbit(sv, ps, 0, key as int) == lb(sv, ps, 0, li));
                assert(kbit(sv, ps, 1, key as int) == lb(sv, ps, 1, li));
                assert(kbit(sv, ps, 2, key as int) == lb(sv, ps, 2, li));
                if tag != 0u8 {
                    lemma_code3(kbit(sv, ps, 0, key as int), kbit(sv, ps, 1, key as int), kbit(sv, ps, 2, key as int));
                } else {
                    if first@[i as int] == 0u8 {
                        assert(!qkey(sv, ps, key));
                    }
                    assert(tag & 1u8 == 0u8 && tag & 2u8 == 0u8 && tag & 4u8 == 0u8) by (bit_vector) requires tag == 0u8;
                }
                assert(keep == q(li));
                lemma_take_filter(s, i as int, q);
                lemma_sel_write(dst@, k3 as int, b as int, seq_filter(s.take(i as int), q), off, keep);
            }
            dst[k3] = off;
            if keep {
                k3 = k3 + 1;
            }
            i = i + 1;
        }
    }
    proof { assert(s.take(k as int) =~= s); }
    k3
}

/// Stage 4: adds the volumes of the listed rows, which qualify.
fn stage_sum(c: &ScanCols, b: usize, k: usize, src: &Vec<u32>, acc: &mut Acc,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(s): Ghost<Seq<int>>, Ghost(t0): Ghost<Tot>)
    requires
        line_cols_ok(c.line, sv), model_ok(sv),
        sel_matches(src@, k as int, b as int, s), rows_in(s, c.line.nl as int),
        forall|i: int| 0 <= i < s.len() ==> qual(sv, ps, #[trigger] s[i]),
        acc_ok(*old(acc), t0), t0.cnt + k <= 0xffff_ffff_ffff_ffff,
    ensures acc_ok(*final(acc), tot_plus(t0, tlist(sv, ps, s))),
    no_unwind
{
    let mut i: usize = 0;
    proof { assert(s.take(0) =~= Seq::<int>::empty()); }
    while i < k
        invariant
            line_cols_ok(c.line, sv), model_ok(sv),
            sel_matches(src@, k as int, b as int, s), rows_in(s, c.line.nl as int),
            forall|i: int| 0 <= i < s.len() ==> qual(sv, ps, #[trigger] s[i]),
            i <= k, t0.cnt + k <= 0xffff_ffff_ffff_ffff,
            acc_ok(*acc, tot_plus(t0, tlist(sv, ps, s.take(i as int)))),
            tot_plus(t0, tlist(sv, ps, s.take(i as int))).cnt == t0.cnt + i,
        decreases k - i,
    {
        let off = src[i];
        let l = b + off as usize;
        let ghost li = l as int;
        proof {
            assert(li == s[i as int]);
            lemma_take_step(s, i as int);
            lemma_tlist_push(sv, ps, s.take(i as int), li);
            assert(qual(sv, ps, li));
            assert(num15(l_price(sv)[li]) && num15(l_disc(sv)[li]));
        }
        let pr = c.line.price[l];
        let dc = c.line.disc[l];
        proof {
            assert(-10_000_000_000_000_000_000_000_000_000_000 < (pr as int) * (100 - dc as int)
                < 10_000_000_000_000_000_000_000_000_000_000) by (nonlinear_arith)
                requires -1_000_000_000_000_000 < (pr as int) < 1_000_000_000_000_000,
                    -1_000_000_000_000_000 < (dc as int) < 1_000_000_000_000_000;
        }
        let v = pr * (100 - dc);
        let ghost tt = tot_plus(t0, tlist(sv, ps, s.take(i as int)));
        proof {
            assert(v as int == vol(sv, li));
            assert(tot1(sv, ps, li) == (Tot { cnt: 1, s_all: v as int, a_all: abs(v as int) }));
        }
        acc_add(acc, v, Ghost(tt));
        i = i + 1;
    }
    proof { assert(s.take(k as int) =~= s); }
}

/// The candidates of a block of `rows` rows (`sel`, offsets from `b`), staged; `sel2` and `first` are scratch buffers.
pub fn gather_staged(c: &ScanCols, x: &Bind, km: &KeyMap, b: usize, k: usize, rows: usize, sel: &mut Vec<u32>,
    sel2: &mut Vec<u32>, first: &mut Vec<u8>, acc: &mut Acc,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(s): Ghost<Seq<int>>, Ghost(t0): Ghost<Tot>)
    requires
        line_cols_ok(c.line, sv), model_ok(sv), bind_ok(*x, ps), keymap_ok(*km, sv, ps),
        sel_matches(old(sel)@, k as int, b as int, s), rows_in(s, c.line.nl as int), k <= old(sel)@.len(),
        old(sel2)@.len() == old(sel)@.len(), old(first)@.len() == old(sel)@.len(),
        acc_ok(*old(acc), t0), t0.cnt + k <= 0xffff_ffff_ffff_ffff,
    ensures
        final(sel)@.len() == old(sel)@.len(), final(sel2)@.len() == old(sel)@.len(), final(first)@.len() == old(sel)@.len(),
        acc_ok(*final(acc), tot_plus(t0, tlist(sv, ps, s))),
    no_unwind
{
    hide(keymap_ok);
    hide(model_ok);
    hide(line_cols_ok);
    hide(bind_ok);
    hide(tlist);
    hide(seq_filter);
    hide(qual);
    let ghost q1 = qa(sv, ps);
    let ghost q2 = qs(sv);
    let ghost q3 = qq(sv, ps);
    proof { reveal(line_cols_ok); }
    if km.code_first || k <= rows / 8 {
        // the tables are cache-resident, or the candidates are sparse (each would read its row's quantity and ship
        // columns at a random place): the code first, then the ship instruction and mode
        let k2 = if km.code_first {
            stage_code(c, x, km, b, k, sel, sel2, Ghost(sv), Ghost(ps), Ghost(s))
        } else {
            stage_code_batched(c, x, km, b, k, sel, sel2, first, Ghost(sv), Ghost(ps), Ghost(s))
        };
        let ghost s2 = seq_filter(s, q3);
        proof { lemma_filter_in(s, q3, c.line.nl as int); lemma_rf_len_filter(s, q3); }
        let k3 = stage_ship(c, b, k2, sel2, sel, Ghost(sv), Ghost(s2));
        let ghost s3 = seq_filter(s2, q2);
        proof {
            lemma_filter_in(s2, q2, c.line.nl as int);
            lemma_rf_len_filter(s2, q2);
            lemma_drop_qty(sv, ps, s);
            lemma_drop_ship(sv, ps, s2);
            lemma_survivors_cf(sv, ps, s);
            assert forall|i: int| 0 <= i < s3.len() implies qual(sv, ps, #[trigger] s3[i]) by {}
        }
        stage_sum(c, b, k3, sel, acc, Ghost(sv), Ghost(ps), Ghost(s3), Ghost(t0));
        return;
    }
    let k2 = stage_qty_any(c, x, b, k, sel, sel2, Ghost(sv), Ghost(ps), Ghost(s));
    let ghost s2 = seq_filter(s, q1);
    proof { lemma_filter_in(s, q1, c.line.nl as int); lemma_rf_len_filter(s, q1); }
    let k3 = stage_ship(c, b, k2, sel2, sel, Ghost(sv), Ghost(s2));
    let ghost s3 = seq_filter(s2, q2);
    proof { lemma_filter_in(s2, q2, c.line.nl as int); lemma_rf_len_filter(s2, q2); }
    let k4 = stage_code_batched(c, x, km, b, k3, sel, sel2, first, Ghost(sv), Ghost(ps), Ghost(s3));
    let ghost s4 = seq_filter(s3, q3);
    proof {
        lemma_filter_in(s3, q3, c.line.nl as int);
        lemma_rf_len_filter(s3, q3);
        lemma_drop_qa(sv, ps, s);
        lemma_drop_ship(sv, ps, s2);
        lemma_drop_qty(sv, ps, s3);
        lemma_survivors(sv, ps, s2);
        assert forall|i: int| 0 <= i < s4.len() implies qual(sv, ps, #[trigger] s4[i]) by {}
    }
    stage_sum(c, b, k4, sel2, acc, Ghost(sv), Ghost(ps), Ghost(s4), Ghost(t0));
}

/// Stage 1 drops no qualifying candidate.
proof fn lemma_drop_qa(sv: StoresView, ps: Seq<Literal>, s: Seq<int>)
    ensures tlist(sv, ps, seq_filter(s, qa(sv, ps))) == tlist(sv, ps, s),
{
    let q = qa(sv, ps);
    assert forall|i: int| 0 <= i < s.len() && !q(#[trigger] s[i]) implies !qual(sv, ps, s[i]) by {
        lemma_qual_lb(sv, ps, s[i]);
    }
    lemma_tlist_filter(sv, ps, s, q);
}

/// Stage 3 drops no qualifying candidate.
proof fn lemma_drop_qty(sv: StoresView, ps: Seq<Literal>, s: Seq<int>)
    ensures tlist(sv, ps, seq_filter(s, qq(sv, ps))) == tlist(sv, ps, s),
{
    let q = qq(sv, ps);
    assert forall|i: int| 0 <= i < s.len() && !q(#[trigger] s[i]) implies !qual(sv, ps, s[i]) by {
        lemma_qual_lb(sv, ps, s[i]);
    }
    lemma_tlist_filter(sv, ps, s, q);
}

/// Stage 2 drops no qualifying candidate.
proof fn lemma_drop_ship(sv: StoresView, ps: Seq<Literal>, s: Seq<int>)
    ensures tlist(sv, ps, seq_filter(s, qs(sv))) == tlist(sv, ps, s),
{
    let q = qs(sv);
    assert forall|i: int| 0 <= i < s.len() && !q(#[trigger] s[i]) implies !qual(sv, ps, s[i]) by {
        lemma_qual_lb(sv, ps, s[i]);
    }
    lemma_tlist_filter(sv, ps, s, q);
}

/// Every survivor of stages 2 and 3 qualifies.
proof fn lemma_survivors(sv: StoresView, ps: Seq<Literal>, s2: Seq<int>)
    ensures ({
        let s3 = seq_filter(s2, qs(sv));
        let s4 = seq_filter(s3, qq(sv, ps));
        forall|i: int| 0 <= i < s4.len() ==> qual(sv, ps, #[trigger] s4[i])
    }),
{
    let s3 = seq_filter(s2, qs(sv));
    let s4 = seq_filter(s3, qq(sv, ps));
    lemma_filter_holds(s2, qs(sv));
    lemma_filter_holds(s3, qq(sv, ps));
    assert forall|i: int| 0 <= i < s4.len() implies qual(sv, ps, #[trigger] s4[i]) by {
        lemma_filter_sub(s3, qq(sv, ps), i);
        let j = choose|j: int| 0 <= j < s3.len() && #[trigger] s3[j] == s4[i];
        assert((qs(sv))(s3[j]));
        assert((qq(sv, ps))(s4[i]));
        lemma_qual_lb(sv, ps, s4[i]);
    }
}

/// Every survivor of the code and ship stages (code first) qualifies.
proof fn lemma_survivors_cf(sv: StoresView, ps: Seq<Literal>, s: Seq<int>)
    ensures ({
        let s2 = seq_filter(s, qq(sv, ps));
        let s3 = seq_filter(s2, qs(sv));
        forall|i: int| 0 <= i < s3.len() ==> qual(sv, ps, #[trigger] s3[i])
    }),
{
    let s2 = seq_filter(s, qq(sv, ps));
    let s3 = seq_filter(s2, qs(sv));
    lemma_filter_holds(s, qq(sv, ps));
    lemma_filter_holds(s2, qs(sv));
    assert forall|i: int| 0 <= i < s3.len() implies qual(sv, ps, #[trigger] s3[i]) by {
        lemma_filter_sub(s2, qs(sv), i);
        let j = choose|j: int| 0 <= j < s2.len() && #[trigger] s2[j] == s3[i];
        assert((qq(sv, ps))(s2[j]));
        assert((qs(sv))(s3[i]));
        lemma_qual_lb(sv, ps, s3[i]);
    }
}

/// The elements of a filtered list satisfy the filter.
proof fn lemma_filter_holds(s: Seq<int>, q: spec_fn(int) -> bool)
    ensures forall|i: int| 0 <= i < seq_filter(s, q).len() ==> q(#[trigger] seq_filter(s, q)[i]),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        lemma_filter_holds(d, q);
        let f = seq_filter(d, q);
        if q(s.last()) {
            assert forall|i: int| 0 <= i < f.push(s.last()).len() implies q(#[trigger] f.push(s.last())[i]) by {
                if i < f.len() { assert(f.push(s.last())[i] == f[i]); }
            }
        }
    }
}

/// A filtered list is no longer than the list.
proof fn lemma_rf_len_filter(s: Seq<int>, q: spec_fn(int) -> bool)
    ensures seq_filter(s, q).len() <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_rf_len_filter(s.drop_last(), q);
    }
}

/// An element of a filtered list is an element of the list.
proof fn lemma_filter_sub(s: Seq<int>, q: spec_fn(int) -> bool, i: int)
    requires 0 <= i < seq_filter(s, q).len(),
    ensures exists|j: int| 0 <= j < s.len() && #[trigger] s[j] == seq_filter(s, q)[i],
    decreases s.len(),
{
    let d = s.drop_last();
    let f = seq_filter(d, q);
    if i < f.len() {
        lemma_filter_sub(d, q, i);
        let j = choose|j: int| 0 <= j < d.len() && #[trigger] d[j] == f[i];
        assert(s[j] == d[j]);
        if q(s.last()) {
            assert(seq_filter(s, q)[i] == f[i]);
        }
    } else {
        assert(q(s.last()));
        assert(seq_filter(s, q)[i] == s.last());
        assert(s[s.len() - 1] == s.last());
    }
}

} // verus!
