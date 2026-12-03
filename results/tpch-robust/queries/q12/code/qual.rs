//! The join path of a call (`count_join`): the lineitem rows are filtered once, the orders rows are read once in row
//! order, and no orders row is read at random.
//! 1. `QualTask` per task over its chunks (`plan::chunk_of`): stages 1-4 of the scan (`scan`) per block, then per
//!    64-row word two bit masks: the qualifying rows (`qword`) and those of slot 1 (`sword`); and the filter bit of
//!    each qualifying row's key in the task's own bit set (`fidx::Filter`; its content is not part of any proof);
//! 2. the task bit sets merged by word ranges (`MergeTask`);
//! 3. the flag index of the orders rows whose key passes the filter (`fidx::build_fidx`);
//! 4. `ProbeTask` per task over the same chunks: the qualifying rows of each word from the masks, their keys, the
//!    priority flag of each key from the flag index, and the slot counts (`plan::chunk_counts`). A key that the filter
//!    does not pass counts in `miss`; then steps 3 and 4 run again with the full filter, which answers every key.
//! Memory: two masks of one bit per lineitem row, the task bit sets, and the entries of the passing orders rows. Each
//! task allocates what it fills (its masks, bit set, merged words, counts and scratch buffers) itself, on the pool
//! thread that runs it.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::common::bits::*;
use crate::agent::common::tz::{tz64, tz_table_array};
use crate::agent::common::selection::*;
use crate::agent::tables::*;
use crate::agent::sums::*;
use crate::agent::scan::*;
use crate::agent::plan::*;
use crate::agent::fidx::*;

verus! {

// ------------------------------------------------------------------------------------------------ masks

/// The qualifying-row word of rows `w0 .. w0 + 64` (rows from `hi` on do not count).
pub open spec fn qword(m: u64, sv: StoresView, q: Probe, w0: int, hi: int) -> bool {
    forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (w0 + u < hi && p_qual(sv, q)(w0 + u))
}

/// The slot-1 word of rows `w0 .. w0 + 64`.
pub open spec fn sword(m: u64, sv: StoresView, q: Probe, w0: int, hi: int) -> bool {
    forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (w0 + u < hi && p_qual(sv, q)(w0 + u) && slot_of(sv, q, w0 + u) == 1)
}

/// The masks of the chunk `[lo, hi)` at word offset `wo`: `wpc` words each.
pub open spec fn chunk_masks(qm: Seq<u64>, sm: Seq<u64>, wo: int, wpc: int, sv: StoresView, q: Probe, lo: int, hi: int) -> bool {
    &&& 0 <= wo && wo + wpc <= qm.len() && qm.len() == sm.len()
    &&& hi - lo <= 64 * wpc
    &&& forall|w: int| 0 <= w < wpc ==> qword(#[trigger] qm[wo + w], sv, q, lo + 64 * w, hi as int) && sword(sm[wo + w], sv, q, lo + 64 * w, hi as int)
}

/// Rows of chunk `ch` of `nch`.
pub open spec fn clo(sv: StoresView, nch: int, ch: int) -> int { split_at(n_l(sv), nch, ch) }
pub open spec fn chi(sv: StoresView, nch: int, ch: int) -> int { split_at(n_l(sv), nch, ch + 1) }

/// The masks of the `cnt` chunks of task `t`.
pub open spec fn task_masks(qm: Seq<u64>, sm: Seq<u64>, cnt: int, wpc: int, t: int, nt: int, nch: int, sv: StoresView, q: Probe) -> bool {
    &&& qm.len() == cnt * wpc && sm.len() == cnt * wpc
    &&& forall|j: int| 0 <= j < cnt ==> #[trigger] chunk_masks(qm, sm, j * wpc, wpc, sv, q,
            clo(sv, nch, chunk_of(t, j, nt)), chi(sv, nch, chunk_of(t, j, nt)))
}

/// A row of `[lo, hi)` is in the range filter exactly when it satisfies the condition.
proof fn lemma_range_filter_contains(lo: int, hi: int, p: spec_fn(int) -> bool, r: int)
    requires lo <= r < hi,
    ensures range_filter(lo, hi, p).contains(r) == p(r),
    decreases hi - lo,
{
    let s = range_filter(lo, hi - 1, p);
    lemma_range_filter_bounds(lo, hi - 1, p);
    if r < hi - 1 {
        lemma_range_filter_contains(lo, hi - 1, p, r);
        if p(hi - 1) {
            assert(s.push(hi - 1).contains(r) == s.contains(r)) by {
                if s.push(hi - 1).contains(r) {
                    let i = choose|i: int| 0 <= i < s.push(hi - 1).len() && #[trigger] s.push(hi - 1)[i] == r;
                    if i < s.len() { assert(s[i] == r); }
                }
                if s.contains(r) {
                    let i = choose|i: int| 0 <= i < s.len() && #[trigger] s[i] == r;
                    assert(s.push(hi - 1)[i] == r);
                }
            }
        }
    } else {
        assert(!s.contains(r)) by {
            if s.contains(r) {
                let i = choose|i: int| 0 <= i < s.len() && #[trigger] s[i] == r;
                assert(s[i] < hi - 1);
            }
        }
        if p(hi - 1) {
            assert(s.push(hi - 1)[s.len() as int] == r);
        } else {
        }
    }
}

/// Setting bit `t` of `m`.
proof fn lemma_or_bit(m: u64, t: u64, u: u64)
    requires t < 64, u < 64,
    ensures bit(m | (1u64 << t), u) == (bit(m, u) || u == t),
{
    assert(((m | (1u64 << t)) >> u) & 1u64 == 1u64 <==> (((m >> u) & 1u64 == 1u64) || u == t)) by (bit_vector)
        requires t < 64, u < 64;
}

/// Per word `w` of the block `[base, end)` from word `wb`: bit `u` is set when row `base + 64 (w - wb) + u` is one of
/// the listed rows `s` (slot-1 word: when also of slot 1).
pub open spec fn block_bits(qm: Seq<u64>, sm: Seq<u64>, wb: int, nbw: int, base: int, s: Seq<int>, sv: StoresView, q: Probe) -> bool {
    forall|w: int, u: u64| #![trigger bit(qm[w], u)] wb <= w < wb + nbw && u < 64 ==> {
        &&& bit(qm[w], u) == s.contains(base + 64 * (w - wb) + u)
        &&& bit(sm[w], u) == (s.contains(base + 64 * (w - wb) + u) && slot_of(sv, q, base + 64 * (w - wb) + u) == 1)
    }
}

/// The words `[wb, wb + nbw)` are zero.
pub open spec fn zero_words(qm: Seq<u64>, sm: Seq<u64>, wb: int, nbw: int) -> bool {
    forall|w: int| #![trigger qm[w]] wb <= w < wb + nbw ==> qm[w] == 0 && sm[w] == 0
}

/// The words outside `[wb, wb + nbw)` are those of `qm0`, `sm0`.
pub open spec fn same_outside(qm: Seq<u64>, sm: Seq<u64>, qm0: Seq<u64>, sm0: Seq<u64>, wb: int, nbw: int) -> bool {
    &&& qm.len() == qm0.len() && sm.len() == sm0.len()
    &&& forall|w: int| #![trigger qm[w]] 0 <= w < qm0.len() && !(wb <= w < wb + nbw) ==> qm[w] == qm0[w] && sm[w] == sm0[w]
}

/// The words `[wo, wd)` of the chunk from `wo` (rows from `lo`) are final.
pub open spec fn done_words(qm: Seq<u64>, sm: Seq<u64>, wo: int, wd: int, lo: int, hi: int, sv: StoresView, q: Probe) -> bool {
    forall|w: int| wo <= w < wd ==>
        qword(#[trigger] qm[w], sv, q, lo + 64 * (w - wo), hi) && sword(sm[w], sv, q, lo + 64 * (w - wo), hi)
}

/// Sets the filter bit of each of the keys `keys[0 .. nq]`.
fn set_filter(fbits: &mut Vec<u64>, keys: &Vec<i64>, nq: usize, fmask: u64)
    requires (fmask >> 6u64) < old(fbits)@.len(), nq <= keys@.len(),
    ensures final(fbits)@.len() == old(fbits)@.len(),
    no_unwind
{
    let mut i: usize = 0;
    while i < nq
        invariant (fmask >> 6u64) < fbits@.len(), fbits@.len() == old(fbits)@.len(), nq <= keys@.len(),
        decreases nq - i,
    {
        let h = hmix_exec(keys[i]);
        let m = fmask;
        let x = (h >> 20) & m;
        let x6 = x >> 6;
        let xb = x & 63;
        let m6 = m >> 6;
        proof {
            assert(x6 <= m6 && xb < 64) by (bit_vector) requires x == (h >> 20u64) & m, x6 == x >> 6u64,
                xb == x & 63u64, m6 == m >> 6u64;
        }
        let wi = x6 as usize;
        let v = fbits[wi] | (1u64 << xb) | (1u64 << fbit2_exec(h));
        fbits[wi] = v;
        i = i + 1;
    }
}

/// One more listed row `r` (word `w`, bit `u`, slot `sl`) set in the block's words.
proof fn lemma_set_step(qm1: Seq<u64>, sm1: Seq<u64>, qm2: Seq<u64>, sm2: Seq<u64>, wb: int, nbw: int, base: int,
    st: Seq<int>, r: int, w: int, u: u64, sl: u8, sv: StoresView, q: Probe)
    requires
        block_bits(qm1, sm1, wb, nbw, base, st, sv, q),
        wb <= w < wb + nbw, u < 64, r == base + 64 * (w - wb) + u, slot_of(sv, q, r) == sl,
        0 <= w < qm1.len(), qm1.len() == sm1.len(),
        qm2 == qm1.update(w, qm1[w] | (1u64 << u)),
        sm2 == if sl == 1 { sm1.update(w, sm1[w] | (1u64 << u)) } else { sm1 },
    ensures
        block_bits(qm2, sm2, wb, nbw, base, st.push(r), sv, q),
{
    assert forall|w2: int, u2: u64| wb <= w2 < wb + nbw && u2 < 64 implies {
        &&& #[trigger] bit(qm2[w2], u2) == st.push(r).contains(base + 64 * (w2 - wb) + u2)
        &&& bit(sm2[w2], u2) == (st.push(r).contains(base + 64 * (w2 - wb) + u2) && slot_of(sv, q, base + 64 * (w2 - wb) + u2) == 1)
    } by {
        let r2 = base + 64 * (w2 - wb) + u2;
        assert(bit(qm1[w2], u2) == st.contains(r2));
        assert(st.push(r).contains(r2) == (st.contains(r2) || r2 == r)) by {
            if st.push(r).contains(r2) {
                let i = choose|i: int| 0 <= i < st.push(r).len() && #[trigger] st.push(r)[i] == r2;
                if i < st.len() { assert(st[i] == r2); }
            }
            if st.contains(r2) {
                let i = choose|i: int| 0 <= i < st.len() && #[trigger] st[i] == r2;
                assert(st.push(r)[i] == r2);
            }
            if r2 == r {
                assert(st.push(r)[st.len() as int] == r2);
            }
        }
        if w2 == w {
            assert((r2 == r) == (u2 == u));
            lemma_or_bit(qm1[w], u, u2);
            if sl == 1 { lemma_or_bit(sm1[w], u, u2); }
        } else {
            if w2 < w {
                assert(r2 < r);
            } else {
                assert(r2 > r);
            }
            assert(qm2[w2] == qm1[w2] && sm2[w2] == sm1[w2]);
        }
    }
}

/// The masks of the listed rows `s` of one block (rows `base + qrow[t]`, slots `qslot[t]`), set in the words from
/// `wb`, which are zero before.
fn set_masks(qm: Vec<u64>, sm: Vec<u64>, wb: usize, nbw: usize, base: usize, nq: usize, qrow: &Vec<u32>,
    qslot: &Vec<u8>, Ghost(s): Ghost<Seq<int>>, Ghost(sv): Ghost<StoresView>, Ghost(q): Ghost<Probe>)
    -> (r: (Vec<u64>, Vec<u64>))
    requires
        qm@.len() == sm@.len(), wb + nbw <= qm@.len(),
        sel_matches(qrow@, nq as int, base as int, s),
        forall|t: int| 0 <= t < nq ==> base <= #[trigger] s[t] < base + 64 * nbw,
        forall|t: int| 0 <= t < nq ==> #[trigger] qslot@[t] == slot_of(sv, q, s[t]),
        qslot@.len() >= nq,
        zero_words(qm@, sm@, wb as int, nbw as int),
    ensures
        same_outside(r.0@, r.1@, qm@, sm@, wb as int, nbw as int),
        block_bits(r.0@, r.1@, wb as int, nbw as int, base as int, s, sv, q),
    no_unwind
{
    let ghost (qm0, sm0) = (qm@, sm@);
    let mut qm = qm;
    let mut sm = sm;
    let _len = qm.len();
    let mut t: usize = 0;
    proof {
        assert(zero_words(qm0, sm0, wb as int, nbw as int));
        assert(qm@ == qm0 && sm@ == sm0);
        assert forall|w: int, u: u64| wb <= w < wb + nbw && u < 64 implies {
            &&& #[trigger] bit(qm@[w], u) == s.take(0).contains(base + 64 * (w - wb) + u)
            &&& bit(sm@[w], u) == (s.take(0).contains(base + 64 * (w - wb) + u) && slot_of(sv, q, base + 64 * (w - wb) + u) == 1)
        } by {
            lemma_bit_zero(u);
            assert(qm0[w] == 0 && sm0[w] == 0);
            assert(!s.take(0).contains(base + 64 * (w - wb) + u));
        }
    }
    while t < nq
        invariant
            qm0.len() == sm0.len(), wb + nbw <= qm0.len(), qm0.len() == _len,
            same_outside(qm@, sm@, qm0, sm0, wb as int, nbw as int),
            sel_matches(qrow@, nq as int, base as int, s), t <= nq, qslot@.len() >= nq,
            forall|t2: int| 0 <= t2 < nq ==> base <= #[trigger] s[t2] < base + 64 * nbw,
            forall|t2: int| 0 <= t2 < nq ==> #[trigger] qslot@[t2] == slot_of(sv, q, s[t2]),
            block_bits(qm@, sm@, wb as int, nbw as int, base as int, s.take(t as int), sv, q),
        decreases nq - t,
    {
        let off = qrow[t] as usize;
        proof { assert(base + off == s[t as int]); }
        let k = off / 64;
        let u = (off % 64) as u64;
        proof {
            assert(off < 64 * nbw);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(off as int, 64);
            assert(off == 64 * k + u);
            assert(k < nbw);
        }
        let w = wb + k;
        let sl = qslot[t];
        let ghost (qm1, sm1) = (qm@, sm@);
        let x = qm[w] | (1u64 << u);
        qm[w] = x;
        if sl == 1 {
            let y = sm[w] | (1u64 << u);
            sm[w] = y;
        }
        proof {
            lemma_take_step(s, t as int);
            assert(qm@ == qm1.update(w as int, qm1[w as int] | (1u64 << u)));
            if sl == 1 {
                assert(sm@ == sm1.update(w as int, sm1[w as int] | (1u64 << u)));
            } else {
                assert(sm@ == sm1);
            }
            lemma_set_step(qm1, sm1, qm@, sm@, wb as int, nbw as int, base as int, s.take(t as int), s[t as int],
                w as int, u, sl, sv, q);
            assert forall|w2: int| 0 <= w2 < qm0.len() && !(wb <= w2 < wb + nbw) implies
                #[trigger] qm@[w2] == qm0[w2] && sm@[w2] == sm0[w2] by {
                assert(qm@[w2] == qm1[w2] && sm@[w2] == sm1[w2]);
            }
        }
        t = t + 1;
    }
    proof {
        assert(s.take(nq as int) =~= s);
    }
    (qm, sm)
}

/// The words of a block `[base, end)` of the chunk from `lo`: `nbw` words from word `kb` of the chunk, inside the
/// chunk's `wpc` words.
proof fn lemma_block_words(lo: int, base: int, end: int, hi: int, wpc: int, kb: int, nbw: int)
    requires
        lo <= base < end <= hi, hi - lo <= 64 * wpc, 64 * kb == base - lo,
        nbw == (end - base + 63) / 64, end == hi || end - base == 4096,
    ensures
        kb + nbw <= wpc, 64 * nbw >= end - base, 64 * (nbw - 1) < end - base,
        end < hi ==> nbw == 64,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(end - base + 63, 64);
    assert(64 * nbw >= end - base && 64 * (nbw - 1) < end - base);
}

/// Row `r` of the block `[base, end)` (below `base + 64 nbw`) is listed exactly when it qualifies; as the rows of a
/// word count only below `hi`, listed is "below `hi` and qualifying".
proof fn lemma_row_listed(base: int, end: int, hi: int, nbw: int, r: int, sv: StoresView, q: Probe)
    requires base <= r < base + 64 * nbw, base < end <= hi, end < hi ==> 64 * nbw == end - base,
    ensures range_filter(base, end, p_qual(sv, q)).contains(r) == (r < hi && p_qual(sv, q)(r)),
{
    let s = range_filter(base, end, p_qual(sv, q));
    if r < end {
        lemma_range_filter_contains(base, end, p_qual(sv, q), r);
    } else {
        lemma_range_filter_bounds(base, end, p_qual(sv, q));
        assert(!s.contains(r)) by {
            if s.contains(r) {
                let i = choose|i: int| 0 <= i < s.len() && #[trigger] s[i] == r;
            }
        }
        assert(end == hi);
    }
}

/// One word of a block after `set_masks`.
proof fn lemma_word_done(qm: Seq<u64>, sm: Seq<u64>, wb: int, nbw: int, base: int, end: int, hi: int, lo: int, wo: int,
    w: int, sv: StoresView, q: Probe)
    requires
        block_bits(qm, sm, wb, nbw, base, range_filter(base, end, p_qual(sv, q)), sv, q),
        lo <= base < end <= hi, 64 * (wb - wo) == base - lo,
        64 * nbw >= end - base, end < hi ==> 64 * nbw == end - base,
        wb <= w < wb + nbw,
    ensures
        qword(qm[w], sv, q, lo + 64 * (w - wo), hi), sword(sm[w], sv, q, lo + 64 * (w - wo), hi),
{
    let s = range_filter(base, end, p_qual(sv, q));
    let w0 = lo + 64 * (w - wo);
    assert(w0 == base + 64 * (w - wb));
    assert forall|u: u64| u < 64 implies #[trigger] bit(qm[w], u) == (w0 + u < hi && p_qual(sv, q)(w0 + u)) by {
        let r = base + 64 * (w - wb) + u;
        assert(bit(qm[w], u) == s.contains(r));
        lemma_row_listed(base, end, hi, nbw, r, sv, q);
    }
    assert forall|u: u64| u < 64 implies #[trigger] bit(sm[w], u) == (w0 + u < hi && p_qual(sv, q)(w0 + u)
        && slot_of(sv, q, w0 + u) == 1) by {
        let r = base + 64 * (w - wb) + u;
        assert(bit(qm[w], u) == s.contains(r));
        assert(bit(sm[w], u) == (s.contains(r) && slot_of(sv, q, r) == 1));
        lemma_row_listed(base, end, hi, nbw, r, sv, q);
    }
}

/// The words of a block after `set_masks`: each word's bits are the qualifying rows (and those of slot 1).
proof fn lemma_block_done(qm: Seq<u64>, sm: Seq<u64>, wb: int, nbw: int, base: int, end: int, hi: int, lo: int, wo: int,
    sv: StoresView, q: Probe)
    requires
        block_bits(qm, sm, wb, nbw, base, range_filter(base, end, p_qual(sv, q)), sv, q),
        lo <= base < end <= hi, 64 * (wb - wo) == base - lo,
        64 * nbw >= end - base, end < hi ==> 64 * nbw == end - base,
    ensures
        forall|w: int| wb <= w < wb + nbw ==> qword(#[trigger] qm[w], sv, q, lo + 64 * (w - wo), hi)
            && sword(sm[w], sv, q, lo + 64 * (w - wo), hi),
{
    assert forall|w: int| wb <= w < wb + nbw implies qword(#[trigger] qm[w], sv, q, lo + 64 * (w - wo), hi)
        && sword(sm[w], sv, q, lo + 64 * (w - wo), hi) by {
        lemma_word_done(qm, sm, wb, nbw, base, end, hi, lo, wo, w, sv, q);
    }
}

/// A chunk whose words before `wd` are final and from `wd` on are zero, with the rows of word `wd` from `hi` on.
proof fn lemma_chunk_end(qm: Seq<u64>, sm: Seq<u64>, wo: int, wpc: int, wd: int, nw: int, lo: int, hi: int, sv: StoresView,
    q: Probe)
    requires
        done_words(qm, sm, wo, wd, lo, hi, sv, q), zero_words(qm, sm, wd, nw - wd),
        0 <= wo <= wd <= wo + wpc, 64 * (wd - wo) >= hi - lo, wo + wpc <= nw, hi - lo <= 64 * wpc,
        qm.len() == nw, sm.len() == nw,
    ensures
        chunk_masks(qm, sm, wo, wpc, sv, q, lo, hi),
        zero_words(qm, sm, wo + wpc, nw - wo - wpc),
{
    assert forall|w: int| 0 <= w < wpc implies qword(#[trigger] qm[wo + w], sv, q, lo + 64 * w, hi)
        && sword(sm[wo + w], sv, q, lo + 64 * w, hi) by {
        if wo + w >= wd {
            assert(wd <= wo + w < wd + (nw - wd));
            assert(lo + 64 * w >= hi);
            assert(qm[wo + w] == 0 && sm[wo + w] == 0);
            assert forall|u: u64| u < 64 implies #[trigger] bit(qm[wo + w], u) == (lo + 64 * w + u < hi
                && p_qual(sv, q)(lo + 64 * w + u)) by { lemma_bit_zero(u); }
            assert forall|u: u64| u < 64 implies #[trigger] bit(sm[wo + w], u) == (lo + 64 * w + u < hi
                && p_qual(sv, q)(lo + 64 * w + u) && slot_of(sv, q, lo + 64 * w + u) == 1) by { lemma_bit_zero(u); }
        } else {
            assert(qword(qm[wo + w], sv, q, lo + 64 * (wo + w - wo), hi));
        }
    }
    lemma_zero_sub(qm, sm, wd, nw - wd, wo + wpc, nw - wo - wpc);
}

/// Fresh masks are zero.
proof fn lemma_zero_new(qm: Seq<u64>, sm: Seq<u64>, n: nat)
    requires qm == Seq::new(n, |_i: int| 0u64), sm == Seq::new(n, |_i: int| 0u64),
    ensures zero_words(qm, sm, 0, n as int),
{
    assert forall|w: int| 0 <= w < 0 + n implies #[trigger] qm[w] == 0 && sm[w] == 0 by {}
}

/// A part of zero words is zero.
proof fn lemma_zero_sub(qm: Seq<u64>, sm: Seq<u64>, a: int, n: int, b: int, m: int)
    requires zero_words(qm, sm, a, n), a <= b, b + m <= a + n,
    ensures zero_words(qm, sm, b, m),
{
    assert(zero_words(qm, sm, a, n));
    assert forall|w: int| #![trigger qm[w]] b <= w < b + m implies qm[w] == 0 && sm[w] == 0 by {
        assert(a <= w && w < a + n);
        assert(qm[w] == 0);
        assert(sm[w] == 0);
    }
}

/// After a block (words `[wb, wb + nbw)` from the first not-final word `wb`): the done words grow by the block, the
/// words after it stay zero.
proof fn lemma_after_block(qm: Seq<u64>, sm: Seq<u64>, qm0: Seq<u64>, sm0: Seq<u64>, wo: int, nw: int, lo: int, hi: int,
    wb: int, nbw: int, sv: StoresView, q: Probe)
    requires
        done_words(qm0, sm0, wo, wb, lo, hi, sv, q),
        zero_words(qm0, sm0, wb, nw - wb),
        same_outside(qm, sm, qm0, sm0, wb, nbw),
        forall|w: int| wb <= w < wb + nbw ==> qword(#[trigger] qm[w], sv, q, lo + 64 * (w - wo), hi)
            && sword(sm[w], sv, q, lo + 64 * (w - wo), hi),
        0 <= wo <= wb, 0 <= nbw, wb + nbw <= nw, qm0.len() == nw,
    ensures
        done_words(qm, sm, wo, wb + nbw, lo, hi, sv, q),
        zero_words(qm, sm, wb + nbw, nw - wb - nbw),
{
    assert forall|w: int| wo <= w < wb + nbw implies
        qword(#[trigger] qm[w], sv, q, lo + 64 * (w - wo), hi) && sword(sm[w], sv, q, lo + 64 * (w - wo), hi) by {
        if w < wb {
            assert(qm[w] == qm0[w] && sm[w] == sm0[w]);
            assert(qword(qm0[w], sv, q, lo + 64 * (w - wo), hi));
        }
    }
    assert forall|w: int| wb + nbw <= w < wb + nbw + (nw - wb - nbw) implies #[trigger] qm[w] == 0 && sm[w] == 0 by {
        assert(qm[w] == qm0[w] && sm[w] == sm0[w]);
        assert(qm0[w] == 0 && sm0[w] == 0);
    }
}

/// The masks of the earlier chunks of a task stay when a block of chunk `j` is set.
proof fn lemma_chunks_kept(qm: Seq<u64>, sm: Seq<u64>, qm0: Seq<u64>, sm0: Seq<u64>, j: int, wpc: int, wb: int, nbw: int,
    t: int, nt: int, nch: int, sv: StoresView, q: Probe)
    requires
        same_outside(qm, sm, qm0, sm0, wb, nbw), j * wpc <= wb, 0 <= j, 0 <= wpc,
        forall|u: int| 0 <= u < j ==> #[trigger] chunk_masks(qm0, sm0, u * wpc, wpc, sv, q,
            clo(sv, nch, chunk_of(t, u, nt)), chi(sv, nch, chunk_of(t, u, nt))),
    ensures
        forall|u: int| 0 <= u < j ==> #[trigger] chunk_masks(qm, sm, u * wpc, wpc, sv, q,
            clo(sv, nch, chunk_of(t, u, nt)), chi(sv, nch, chunk_of(t, u, nt))),
{
    assert forall|u: int| 0 <= u < j implies #[trigger] chunk_masks(qm, sm, u * wpc, wpc, sv, q,
        clo(sv, nch, chunk_of(t, u, nt)), chi(sv, nch, chunk_of(t, u, nt))) by {
        assert(chunk_masks(qm0, sm0, u * wpc, wpc, sv, q, clo(sv, nch, chunk_of(t, u, nt)), chi(sv, nch, chunk_of(t, u, nt))));
        assert((u + 1) * wpc <= j * wpc) by (nonlinear_arith) requires u + 1 <= j, wpc >= 0;
        assert((u + 1) * wpc == u * wpc + wpc) by (nonlinear_arith);
        assert(0 <= u * wpc) by (nonlinear_arith) requires u >= 0, wpc >= 0;
        assert forall|w: int| 0 <= w < wpc implies #[trigger] qm[u * wpc + w] == qm0[u * wpc + w]
            && sm[u * wpc + w] == sm0[u * wpc + w] by {
            assert(!(wb <= u * wpc + w < wb + nbw));
        }
    }
}

// ------------------------------------------------------------------------------------------------ 1: qualifying rows

pub struct QualOut {
    pub qm: Vec<u64>,
    pub sm: Vec<u64>,
    pub fbits: Vec<u64>,
    pub omin: i64,
    pub omax: i64,
}

/// The keys of orders rows `[lo, hi)` are in `[mn, mx]`.
pub open spec fn keys_within(okey: Seq<i64>, lo: int, hi: int, mn: i64, mx: i64) -> bool {
    forall|r: int| lo <= r < hi ==> mn <= #[trigger] okey[r] <= mx
}

/// The least and greatest key of orders rows `[lo, hi)` (`lo < hi`).
fn key_range(okey: &[i64], no: usize, lo: usize, hi: usize) -> (r: (i64, i64))
    requires okey@.len() == no, lo < hi <= no,
    ensures keys_within(okey@, lo as int, hi as int, r.0, r.1), r.0 <= r.1,
    no_unwind
{
    let mut mn = okey[lo];
    let mut mx = okey[lo];
    let mut i = lo + 1;
    while i < hi
        invariant okey@.len() == no, lo < i <= hi <= no, mn <= mx, keys_within(okey@, lo as int, i as int, mn, mx),
        decreases hi - i,
    {
        let k = okey[i];
        mn = if k < mn { k } else { mn };
        mx = if k > mx { k } else { mx };
        i = i + 1;
    }
    (mn, mx)
}

/// Stages 1-4 over the chunks of task `t`: the masks of each chunk and the filter bits of the qualifying keys (a bit
/// set of `nfw` words when `use_f`). The task allocates its masks, bit set and scratch buffers in `run`.
pub struct QualTask {
    pub c: Cols,
    pub q: Probe,
    pub t: usize,
    pub nt: usize,
    pub nch: usize,
    pub cnt: usize,
    pub wpc: usize,
    pub use_f: bool,
    pub nfw: usize,
    pub fmask: u64,
    pub olo: usize,
    pub ohi: usize,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for QualTask {
    type Output = QualOut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& probe_ok(self.q)
        &&& 1 <= self.nt && self.t < self.nt && 1 <= self.nch
        &&& chunks_ok(self.t as int, self.nt as int, self.nch as int, self.cnt as int)
        &&& self.c.nl / self.nch + 1 <= 64 * self.wpc
        &&& self.cnt * self.wpc <= usize::MAX
        &&& self.use_f ==> (self.fmask >> 6u64) < self.nfw
        &&& self.olo <= self.ohi <= self.c.no
    }

    open spec fn post(&self, out: QualOut) -> bool {
        &&& task_masks(out.qm@, out.sm@, self.cnt as int, self.wpc as int, self.t as int, self.nt as int, self.nch as int,
                self.sv@, self.q)
        &&& self.use_f ==> out.fbits@.len() == self.nfw
        &&& self.olo < self.ohi ==> out.omin <= out.omax
            && keys_within(ok(self.sv@), self.olo as int, self.ohi as int, out.omin, out.omax)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.c.nl as u64)
    }

    fn run(self) -> (out: QualOut) {
        let QualTask { c, q, t, nt, nch, cnt, wpc, use_f, nfw, fmask, olo, ohi, sv } = self;
        // the masks start at zero: each block sets the bits of its rows (`set_masks`), the filter bits are or-ed in
        let words = cnt * wpc;
        let mut qm = vec![0u64; words];
        let mut sm = vec![0u64; words];
        let mut fbits = if use_f { vec![0u64; nfw] } else { Vec::new() };
        let mut bf = new_bufs();
        proof {
            assert(qm@ =~= Seq::new((cnt * wpc) as nat, |_i: int| 0u64));
            assert(sm@ =~= Seq::new((cnt * wpc) as nat, |_i: int| 0u64));
        }
        let table = tz_table_array();
        let n = c.nl;
        let ghost nw = (cnt * wpc) as int;
        let ghost nfb = fbits@.len();
        let ghost (pd1, pm) = (p_dates(sv@, q), p_mode(sv@, q));
        proof { lemma_zero_new(qm@, sm@, (cnt * wpc) as nat); }
        let mut j: usize = 0;
        let mut ch: usize = t;
        proof {
            assert(chunk_of(t as int, 0, nt as int) == t);
        }
        while j < cnt
            invariant
                cols_ok(c, sv@), probe_ok(q), bufs_ok(bf), n == c.nl, table@.len() == 64,
                pd1 == p_dates(sv@, q), pm == p_mode(sv@, q),
                1 <= nt, t < nt, 1 <= nch, chunks_ok(t as int, nt as int, nch as int, cnt as int),
                n / nch + 1 <= 64 * wpc, nw == cnt * wpc, nw <= usize::MAX,
                qm@.len() == nw, sm@.len() == nw, fbits@.len() == nfb,
                use_f ==> (fmask >> 6u64) < nfb,
                j <= cnt, j < cnt ==> ch == chunk_of(t as int, j as int, nt as int),
                forall|u: int| 0 <= u < j ==> #[trigger] chunk_masks(qm@, sm@, u * wpc, wpc as int, sv@, q,
                    clo(sv@, nch as int, chunk_of(t as int, u, nt as int)), chi(sv@, nch as int, chunk_of(t as int, u, nt as int))),
                zero_words(qm@, sm@, j * wpc, nw - j * wpc),
            decreases cnt - j,
        {
            proof {
                assert(chunk_of(t as int, j as int, nt as int) < nch);
                lemma_split(n as int, nch as int, ch as int);
                assert((j + 1) * wpc <= cnt * wpc) by (nonlinear_arith) requires j + 1 <= cnt, wpc >= 0;
                assert((j + 1) * wpc == j * wpc + wpc) by (nonlinear_arith);
            }
            let lo = ch * (n / nch) + if ch < n % nch { ch } else { n % nch };
            let hi = lo + n / nch + if ch < n % nch { 1usize } else { 0usize };
            let wo = j * wpc;
            let mut base = lo;
            let mut kq: usize = 0;
            let ghost mut wd: int = wo as int;
            proof {
                assert(wd == j * wpc);
                assert(zero_words(qm@, sm@, wd, nw - wd));
            }
            while base < hi
                invariant
                    base < hi ==> 64 * kq == base - lo, kq <= wpc,
                    cols_ok(c, sv@), probe_ok(q), bufs_ok(bf), n == c.nl, table@.len() == 64,
                    pd1 == p_dates(sv@, q), pm == p_mode(sv@, q),
                    lo == clo(sv@, nch as int, ch as int), hi == chi(sv@, nch as int, ch as int), lo <= hi <= n,
                    hi - lo <= 64 * wpc, wo == j * wpc, wo + wpc <= nw, nw <= usize::MAX, j < cnt,
                    qm@.len() == nw, sm@.len() == nw, fbits@.len() == nfb,
                    use_f ==> (fmask >> 6u64) < nfb,
                    lo <= base <= hi,
                    chunk_of(t as int, j as int, nt as int) == ch,
                    forall|u: int| 0 <= u < j ==> #[trigger] chunk_masks(qm@, sm@, u * wpc, wpc as int, sv@, q,
                        clo(sv@, nch as int, chunk_of(t as int, u, nt as int)), chi(sv@, nch as int, chunk_of(t as int, u, nt as int))),
                    base < hi ==> wd == wo + kq, wo <= wd <= wo + wpc, 64 * (wd - wo) >= base - lo,
                    done_words(qm@, sm@, wo as int, wd, lo as int, hi as int, sv@, q),
                    zero_words(qm@, sm@, wd, nw - wd),
                decreases hi - base,
            {
                let end = if hi - base >= BLOCK { base + BLOCK } else { hi };
                let nbw = (end - base + 63) / 64;
                proof {
                    lemma_block_words(lo as int, base as int, end as int, hi as int, wpc as int, kq as int, nbw as int);
                }
                let wb = wo + kq;
                let nc = collect_cands(&c, &q, base, end, &mut bf.cand, &table, sv);
                let ghost s1 = range_filter(base as int, end as int, pd1);
                proof {
                    lemma_range_filter_bounds(base as int, end as int, pd1);
                }
                mode_offsets(&c, base, nc, &bf.cand, &mut bf.ma, &mut bf.ml, Ghost(s1), sv);
                mode_first(&c, nc, &bf.ma, &mut bf.mf, sv);
                let nq = mode_select(&c, &q, base, nc, &bf.cand, &bf.ma, &bf.ml, &bf.mf, &mut bf.qrow, &mut bf.qslot, Ghost(s1), sv);
                let ghost s12 = seq_filter(s1, pm);
                proof {
                    lemma_filter_range_filter(base as int, end as int, pd1, pm);
                    lemma_range_filter_bounds(base as int, end as int, p_qual(sv@, q));
                    assert(rows_in(s12, c.nl as int));
                    assert forall|t2: int| 0 <= t2 < nq implies base <= #[trigger] s12[t2] < base + 64 * nbw by {
                        assert(s12 == range_filter(base as int, end as int, p_qual(sv@, q)));
                    }
                    assert(wb as int == wo + kq);
                    assert(kq + nbw <= wpc);
                    assert(wb as int == wd);
                    lemma_zero_sub(qm@, sm@, wd, nw - wd, wb as int, nbw as int);
                }
                let ghost (qm0, sm0) = (qm@, sm@);
                let (qm2, sm2) = set_masks(qm, sm, wb, nbw, base, nq, &bf.qrow, &bf.qslot, Ghost(s12), sv, Ghost(q));
                qm = qm2;
                sm = sm2;
                proof { assert(same_outside(qm@, sm@, qm0, sm0, wb as int, nbw as int)); }
                if use_f {
                    order_keys(&c, base, nq, &bf.qrow, &mut bf.qkey, Ghost(s12), sv);
                    set_filter(&mut fbits, &bf.qkey, nq, fmask);
                }
                proof {
                    let s = range_filter(base as int, end as int, p_qual(sv@, q));
                    assert(s12 == s);
                    lemma_block_done(qm@, sm@, wb as int, nbw as int, base as int, end as int, hi as int, lo as int, wo as int, sv@, q);
                    lemma_after_block(qm@, sm@, qm0, sm0, wo as int, nw, lo as int, hi as int, wb as int, nbw as int, sv@, q);
                    wd = wb + nbw;
                    assert(j * wpc <= wb);
                    lemma_chunks_kept(qm@, sm@, qm0, sm0, j as int, wpc as int, wb as int, nbw as int, t as int, nt as int,
                        nch as int, sv@, q);
                }
                base = end;
                if base < hi {
                    kq = kq + 64;
                }
            }
            proof {
                // every word of the chunk: rows before `hi` done, rows from `hi` zero
                lemma_chunk_end(qm@, sm@, wo as int, wpc as int, wd, nw, lo as int, hi as int, sv@, q);
                assert((j + 1) * wpc == j * wpc + wpc) by (nonlinear_arith);
                if j + 1 < cnt {
                    assert(chunk_of(t as int, j + 1, nt as int) == ch + nt) by (nonlinear_arith)
                        requires ch == chunk_of(t as int, j as int, nt as int);
                }
            }
            j = j + 1;
            if j < cnt {
                ch = ch + nt;
            }
        }
        // the key range of this task's share of orders
        let (omin, omax) = if olo < ohi { key_range(c.okey, c.no, olo, ohi) } else { (0i64, 0i64) };
        QualOut { qm, sm, fbits, omin, omax }
    }
}

// ------------------------------------------------------------------------------------------------ 2: merge

/// Words `[lo, hi)` of the union of the task bit sets (allocated in `run`).
pub struct MergeTask {
    pub srcs: Arc<Vec<Vec<u64>>>,
    pub ns: usize,
    pub nfw: usize,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for MergeTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& self.srcs@.len() == self.ns
        &&& forall|s: int| 0 <= s < self.ns ==> (#[trigger] self.srcs@[s])@.len() == self.nfw
        &&& self.lo <= self.hi <= self.nfw
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        out@.len() == self.hi - self.lo
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let MergeTask { srcs, ns, nfw, lo, hi } = self;
        let mut out = vec![0u64; hi - lo];
        let mut s: usize = 0;
        while s < ns
            invariant
                srcs@.len() == ns, forall|s2: int| 0 <= s2 < ns ==> (#[trigger] srcs@[s2])@.len() == nfw,
                lo <= hi <= nfw, out@.len() == hi - lo, s <= ns,
            decreases ns - s,
        {
            let src = &srcs[s];
            proof { assert(src@.len() == nfw); }
            let mut w = lo;
            while w < hi
                invariant src@.len() == nfw, lo <= w <= hi <= nfw, out@.len() == hi - lo,
                decreases hi - w,
            {
                let v = out[w - lo] | src[w];
                out[w - lo] = v;
                w = w + 1;
            }
            s = s + 1;
        }
        out
    }
}

/// The union of the task bit sets (`nfw` words each), with `nt` tasks.
fn merge_bits(srcs: Vec<Vec<u64>>, nfw: usize, nt: usize, dispatch: &mut Dispatch) -> (r: Result<Vec<u64>, WorkerFailure>)
    requires
        1 <= nt <= MAX_WORKERS, srcs@.len() >= 1,
        forall|s: int| 0 <= s < srcs@.len() ==> (#[trigger] srcs@[s])@.len() == nfw,
    ensures r matches Ok(v) ==> v@.len() == nfw,
{
    let ns = srcs.len();
    let srcs = Arc::new(srcs);
    let mut tasks: Vec<MergeTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            1 <= nt <= MAX_WORKERS, t <= nt, srcs@.len() == ns,
            forall|s: int| 0 <= s < ns ==> (#[trigger] srcs@[s])@.len() == nfw,
            tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre()
                && tasks@[u].lo == split_at(nfw as int, nt as int, u) && tasks@[u].hi == split_at(nfw as int, nt as int, u + 1),
        decreases nt - t,
    {
        proof { lemma_split(nfw as int, nt as int, t as int); }
        let lo = t * (nfw / nt) + if t < nfw % nt { t } else { nfw % nt };
        let hi = lo + nfw / nt + if t < nfw % nt { 1usize } else { 0usize };
        tasks.push(MergeTask { srcs: Arc::clone(&srcs), ns, nfw, lo, hi });
        t = t + 1;
    }
    let ghost tasks0 = tasks@;
    let mut outs = if nt == 1 {
        let task = tasks.pop().unwrap();
        proof { assert(task == tasks0[0]); }
        let o = task.run();
        let mut v: Vec<Vec<u64>> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        }
    };
    proof {
        assert forall|u: int| 0 <= u < nt implies (#[trigger] outs@[u])@.len()
            == split_at(nfw as int, nt as int, u + 1) - split_at(nfw as int, nt as int, u) by {
            assert(tasks0[u].post(outs@[u]));
        }
    }
    let ghost outs0 = outs@;
    // the pieces in task order: popped twice
    let mut rev: Vec<Vec<u64>> = Vec::new();
    while outs.len() > 0
        invariant
            outs@.len() + rev@.len() == nt, outs0.len() == nt, outs@ == outs0.subrange(0, outs@.len() as int),
            forall|i: int| 0 <= i < rev@.len() ==> #[trigger] rev@[i] == outs0[nt - 1 - i],
        decreases outs@.len(),
    {
        let o = outs.pop().unwrap();
        rev.push(o);
    }
    let mut bits: Vec<u64> = Vec::new();
    let mut t: usize = 0;
    proof { lemma_split(nfw as int, nt as int, 0); }
    while t < nt
        invariant
            1 <= nt <= MAX_WORKERS, t <= nt, outs0.len() == nt, rev@.len() == nt - t,
            forall|i: int| 0 <= i < rev@.len() ==> #[trigger] rev@[i] == outs0[nt - 1 - i],
            forall|u: int| 0 <= u < nt ==> (#[trigger] outs0[u])@.len()
                == split_at(nfw as int, nt as int, u + 1) - split_at(nfw as int, nt as int, u),
            bits@.len() == split_at(nfw as int, nt as int, t as int),
        decreases nt - t,
    {
        proof { lemma_split(nfw as int, nt as int, t as int); }
        let mut o = rev.pop().unwrap();
        proof { assert(o == outs0[t as int]); }
        bits.append(&mut o);
        t = t + 1;
    }
    proof { lemma_split(nfw as int, nt as int, (nt - 1) as int); }
    Ok(bits)
}

// ------------------------------------------------------------------------------------------------ 4: probe

/// The qualifying rows of `[base, end)` from their mask words (words from `wb`, rows from `base`; the block lies in
/// the chunk `[lo, hi)` of words from `wo`), as offsets from `base` in `prow`, with their slots in `pslot`.
fn collect_quals(qm: &Vec<u64>, sm: &Vec<u64>, wo: usize, wpc: usize, lo: usize, hi: usize, base: usize, end: usize,
    kb: usize, prow: &mut Vec<u32>, pslot: &mut Vec<u8>, table: &[u8; 64], Ghost(sv): Ghost<StoresView>, Ghost(q): Ghost<Probe>)
    -> (nq: usize)
    requires
        chunk_masks(qm@, sm@, wo as int, wpc as int, sv, q, lo as int, hi as int),
        lo <= base <= end <= hi, 64 * kb == base - lo, end - base <= BLOCK, end == hi || end - base == BLOCK,
        old(prow)@.len() == BLOCK, old(pslot)@.len() == BLOCK, table@.len() == 64,
    ensures
        final(prow)@.len() == BLOCK, final(pslot)@.len() == BLOCK,
        sel_matches(final(prow)@, nq as int, base as int, range_filter(base as int, end as int, p_qual(sv, q))),
        forall|t: int| 0 <= t < nq ==> #[trigger] final(pslot)@[t] == slot_of(sv, q, range_filter(base as int, end as int, p_qual(sv, q))[t]),
    no_unwind
{
    let ghost p = p_qual(sv, q);
    let _len = qm.len();
    let mut nq: usize = 0;
    let mut w = base;
    let mut k = kb;
    proof {
        assert(range_filter(base as int, base as int, p) =~= Seq::<int>::empty());
    }
    while w < end
        invariant
            w < end ==> 64 * k == w - lo, _len == qm@.len(), 64 * kb == base - lo,
            end < hi ==> end == base + 4096,
            chunk_masks(qm@, sm@, wo as int, wpc as int, sv, q, lo as int, hi as int),
            lo <= base <= w <= end <= hi, end - base <= BLOCK,
            end == hi || end - base == BLOCK,
            prow@.len() == BLOCK, pslot@.len() == BLOCK, table@.len() == 64,
            p == p_qual(sv, q),
            nq <= w - base,
            sel_matches(prow@, nq as int, base as int, range_filter(base as int, w as int, p)),
            forall|t: int| 0 <= t < nq ==> #[trigger] pslot@[t] == slot_of(sv, q, range_filter(base as int, w as int, p)[t]),
        decreases end - w,
    {
        let we = if end - w >= 64 { w + 64 } else { end };
        proof {
            assert(k < wpc);
            assert(qm@.len() == _len);
            if end < hi {
                assert(w + 64 <= end);
            }
            assert(qword(qm@[wo + k], sv, q, lo + 64 * k, hi as int) && sword(sm@[wo + k], sv, q, lo + 64 * k, hi as int));
        }
        let mut m = qm[wo + k];
        let sw = sm[wo + k];
        let ghost mut pos: int = 0;
        proof {
            assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (0 <= u < we - w && p(w + u)) by {
                assert(bit(m, u) == (lo + 64 * k + u < hi && p(lo + 64 * k + u)));
            }
        }
        while m != 0
            invariant
                lo <= base <= w < we <= end <= hi, we - w <= 64, end - base <= BLOCK,
                prow@.len() == BLOCK, pslot@.len() == BLOCK, table@.len() == 64,
                p == p_qual(sv, q),
                0 <= pos <= we - w,
                nq <= w - base + pos,
                forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (pos <= u < we - w && p(w + u)),
                forall|u: u64| u < 64 ==> #[trigger] bit(sw, u) == (w + u < hi && p(w + u) && slot_of(sv, q, w + u) == 1),
                sel_matches(prow@, nq as int, base as int, range_filter(base as int, w + pos, p)),
                forall|t: int| 0 <= t < nq ==> #[trigger] pslot@[t] == slot_of(sv, q, range_filter(base as int, w + pos, p)[t]),
            decreases we - w - pos,
        {
            proof { lemma_first_bit(m); }
            let t = tz64(m, table) as u64;
            proof {
                assert(bit(m, t));
                assert forall|r: int| w + pos <= r < w + t implies !#[trigger] p(r) by {
                    let u = (r - w) as u64;
                    assert(!bit(m, u));
                }
                lemma_range_filter_skip(base as int, w + pos, w + t, p);
            }
            let ghost m1 = m;
            m = m & (m - 1);
            proof {
                assert(m1 - 1 == sub(m1, 1));
                assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (t + 1 <= u < we - w && p(w + u)) by {
                    lemma_clear_lowest(m1, t, u);
                }
            }
            let off = (w - base + t as usize) as u32;
            let bb = (sw >> t) & 1;
            proof {
                assert(bb <= 1 && ((bb == 1) == bit(sw, t))) by (bit_vector) requires bb == (sw >> t) & 1u64, t < 64;
            }
            let sl: u8 = bb as u8;
            let ghost f0 = range_filter(base as int, w + t, p);
            proof {
                lemma_sel_write(prow@, nq as int, base as int, f0, off, true);
                assert(range_filter(base as int, w + t + 1, p) == f0.push(w + t));
                assert(bit(sw, t) == (slot_of(sv, q, w + t) == 1));
                assert((sl == 1) == bit(sw, t));
                assert(slot_of(sv, q, w + t) == 0 || slot_of(sv, q, w + t) == 1);
            }
            let ghost ps0 = pslot@;
            prow[nq] = off;
            pslot[nq] = sl;
            proof {
                let f1 = f0.push(w + t);
                assert forall|t2: int| 0 <= t2 < nq + 1 implies #[trigger] pslot@[t2] == slot_of(sv, q, f1[t2]) by {
                    if t2 < nq { assert(pslot@[t2] == ps0[t2]); assert(f1[t2] == f0[t2]); }
                }
            }
            nq = nq + 1;
            proof { pos = t + 1; }
        }
        proof {
            assert forall|r: int| w + pos <= r < we implies !#[trigger] p(r) by {
                let u = (r - w) as u64;
                assert(!bit(m, u)) by { lemma_bit_zero(u); }
            }
            lemma_range_filter_skip(base as int, w + pos, we as int, p);
        }
        w = we;
        if w < end {
            k = k + 1;
        }
    }
    nq
}

/// Stage 5 of the probe: per listed key `keys[t]`, its order's status (`flag_find`).
pub open spec fn status_ok(st: Seq<u8>, keys: Seq<i64>, n: int, sv: StoresView) -> bool {
    forall|t: int| 0 <= t < n ==> {
        &&& #[trigger] st[t] <= 3
        &&& st[t] <= 1 ==> ent_ok(sv, keys[t], st[t])
        &&& st[t] == 2 ==> !has_key(ok(sv), keys[t])
    }
}

fn order_flags(fi: &FlagIdx, nq: usize, qkey: &Vec<i64>, st: &mut Vec<u8>, Ghost(sv): Ghost<StoresView>)
    requires fidx_ok(fi, sv), qkey@.len() == BLOCK, nq <= BLOCK, old(st)@.len() == BLOCK,
    ensures
        final(st)@.len() == BLOCK,
        status_ok(final(st)@, qkey@, nq as int, sv),
        fi.filt.full ==> forall|t: int| 0 <= t < nq ==> #[trigger] final(st)@[t] != 3,
    no_unwind
{
    let mut t: usize = 0;
    while t < nq
        invariant
            fidx_ok(fi, sv), qkey@.len() == BLOCK, nq <= BLOCK, st@.len() == BLOCK, t <= nq,
            status_ok(st@, qkey@, t as int, sv),
            fi.filt.full ==> forall|u: int| 0 <= u < t ==> #[trigger] st@[u] != 3,
        decreases nq - t,
    {
        let r = flag_find(fi, qkey[t], Ghost(sv));
        let ghost st0 = st@;
        st[t] = r;
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies {
                &&& #[trigger] st@[u] <= 3
                &&& st@[u] <= 1 ==> ent_ok(sv, qkey@[u], st@[u])
                &&& st@[u] == 2 ==> !has_key(ok(sv), qkey@[u])
            } by {
                if u < t { assert(st@[u] == st0[u]); }
            }
            if fi.filt.full {
                assert forall|u: int| 0 <= u < t + 1 implies #[trigger] st@[u] != 3 by {
                    if u < t { assert(st@[u] == st0[u]); }
                }
            }
        }
        t = t + 1;
    }
}

/// Stage 6 of the probe: adds the slot terms of the listed rows `s` to `acc`; a row whose order is unknown adds to
/// `miss`.
fn count_flags(nq: usize, qslot: &Vec<u8>, st: &Vec<u8>, qkey: &Vec<i64>, acc: &mut Counts,
    Ghost(s): Ghost<Seq<int>>, Ghost(sv): Ghost<StoresView>, Ghost(q): Ghost<Probe>)
    requires
        s.len() == nq,
        qslot@.len() == BLOCK, st@.len() == BLOCK, qkey@.len() == BLOCK, nq <= BLOCK,
        forall|t: int| 0 <= t < nq ==> #[trigger] qslot@[t] == slot_of(sv, q, s[t]),
        forall|t: int| 0 <= t < nq ==> #[trigger] qkey@[t] == lok(sv)[s[t]],
        status_ok(st@, qkey@, nq as int, sv),
        old(acc).h0 <= old(acc).n0, old(acc).h1 <= old(acc).n1,
        total(*old(acc)) + nq <= u64::MAX,
    ensures
        final(acc).h0 <= final(acc).n0, final(acc).h1 <= final(acc).n1,
        total(*final(acc)) <= total(*old(acc)) + nq,
        final(acc).miss >= old(acc).miss,
        (forall|t: int| 0 <= t < nq ==> #[trigger] st@[t] != 3) ==> final(acc).miss == old(acc).miss,
        final(acc).miss == 0 ==> partial_ok(*final(acc), sv, q, s, nq as int,
            old(acc).n0 as int, old(acc).h0 as int, old(acc).n1 as int, old(acc).h1 as int),
    no_unwind
{
    let ghost (n0, h0, n1, h1, m0) = (acc.n0 as int, acc.h0 as int, acc.n1 as int, acc.h1 as int, acc.miss as int);
    let ghost tot0 = total(*acc);
    let mut t: usize = 0;
    proof {
        lemma_terms_01(sv, q);
        assert(s.take(0) =~= Seq::<int>::empty());
    }
    while t < nq
        invariant
            s.len() == nq,
            qslot@.len() == BLOCK, st@.len() == BLOCK, qkey@.len() == BLOCK, nq <= BLOCK,
            forall|u: int| 0 <= u < nq ==> #[trigger] qslot@[u] == slot_of(sv, q, s[u]),
            forall|u: int| 0 <= u < nq ==> #[trigger] qkey@[u] == lok(sv)[s[u]],
            status_ok(st@, qkey@, nq as int, sv),
            t <= nq,
            acc.h0 <= acc.n0, acc.h1 <= acc.n1,
            total(*acc) <= tot0 + t, tot0 + nq <= u64::MAX,
            acc.miss >= m0,
            (forall|u: int| 0 <= u < nq ==> #[trigger] st@[u] != 3) ==> acc.miss == m0,
            acc.miss == 0 ==> partial_ok(*acc, sv, q, s, t as int, n0, h0, n1, h1),
            forall|i: int| 0 <= #[trigger] t_n(sv, q, 0)(i) <= 1,
            forall|i: int| 0 <= #[trigger] t_h(sv, q, 0)(i) <= 1,
            forall|i: int| 0 <= #[trigger] t_n(sv, q, 1)(i) <= 1,
            forall|i: int| 0 <= #[trigger] t_h(sv, q, 1)(i) <= 1,
        decreases nq - t,
    {
        let ghost i = s[t as int];
        let x = st[t];
        proof {
            lemma_take_step(s, t as int);
            lemma_seq_sum_push(s.take(t as int), i, t_n(sv, q, 0));
            lemma_seq_sum_push(s.take(t as int), i, t_h(sv, q, 0));
            lemma_seq_sum_push(s.take(t as int), i, t_n(sv, q, 1));
            lemma_seq_sum_push(s.take(t as int), i, t_h(sv, q, 1));
            assert(qkey@[t as int] == lok(sv)[i]);
            assert(st@[t as int] <= 3);
        }
        if x == 3 {
            acc.miss = acc.miss + 1;
        } else if x <= 1 {
            proof {
                assert(ent_ok(sv, lok(sv)[i], x));
                assert(has_order(sv, i));
                assert((x == 1) == high_order(sv, i));
            }
            let h: u64 = x as u64;
            if qslot[t] == 0 {
                acc.n0 = acc.n0 + 1;
                acc.h0 = acc.h0 + h;
            } else {
                acc.n1 = acc.n1 + 1;
                acc.h1 = acc.h1 + h;
            }
        } else {
            proof { assert(!has_order(sv, i)); }
        }
        t = t + 1;
    }
    proof {
        assert(s.take(nq as int) =~= s);
    }
}

/// The counts of the chunk `[lo, hi)` from its masks (words from `wo`).
fn probe_range(fi: &FlagIdx, c: &Cols, q: &Probe, qm: &Vec<u64>, sm: &Vec<u64>, wo: usize, wpc: usize, lo: usize, hi: usize,
    bf: &mut Bufs, Ghost(sv): Ghost<StoresView>) -> (acc: Counts)
    requires
        cols_ok(*c, sv), probe_ok(*q), fidx_ok(fi, sv), lo <= hi <= c.nl, bufs_ok(*old(bf)),
        chunk_masks(qm@, sm@, wo as int, wpc as int, sv, *q, lo as int, hi as int),
    ensures
        bufs_ok(*final(bf)),
        acc_ok2(acc, sv, *q, lo as int, hi as int),
        fi.filt.full ==> acc.miss == 0,
    no_unwind
{
    let table = tz_table_array();
    let mut acc = Counts { n0: 0, h0: 0, n1: 0, h1: 0, miss: 0 };
    proof { lemma_terms_01(sv, *q); }
    let mut base = lo;
    let mut kp: usize = 0;
    while base < hi
        invariant
            cols_ok(*c, sv), probe_ok(*q), fidx_ok(fi, sv), lo <= base <= hi <= c.nl,
            base < hi ==> 64 * kp == base - lo, kp <= wpc,
            bufs_ok(*bf),
            table@.len() == 64,
            chunk_masks(qm@, sm@, wo as int, wpc as int, sv, *q, lo as int, hi as int),
            acc_ok2(acc, sv, *q, lo as int, base as int),
            fi.filt.full ==> acc.miss == 0,
            forall|i: int| 0 <= #[trigger] t_n(sv, *q, 0)(i) <= 1,
            forall|i: int| 0 <= #[trigger] t_h(sv, *q, 0)(i) <= 1,
            forall|i: int| 0 <= #[trigger] t_n(sv, *q, 1)(i) <= 1,
            forall|i: int| 0 <= #[trigger] t_h(sv, *q, 1)(i) <= 1,
        decreases hi - base,
    {
        let end = if hi - base >= BLOCK { base + BLOCK } else { hi };
        let nq = collect_quals(qm, sm, wo, wpc, lo, hi, base, end, kp, &mut bf.qrow, &mut bf.qslot, &table, Ghost(sv), Ghost(*q));
        let ghost s = range_filter(base as int, end as int, p_qual(sv, *q));
        proof {
            lemma_range_filter_bounds(base as int, end as int, p_qual(sv, *q));
            lemma_range_filter_len(base as int, end as int, p_qual(sv, *q));
            assert(rows_in(s, c.nl as int));
        }
        order_keys(c, base, nq, &bf.qrow, &mut bf.qkey, Ghost(s), Ghost(sv));
        order_flags(fi, nq, &bf.qkey, &mut bf.mf, Ghost(sv));
        let ghost acc0 = acc;
        count_flags(nq, &bf.qslot, &bf.mf, &bf.qkey, &mut acc, Ghost(s), Ghost(sv), Ghost(*q));
        proof {
            if acc.miss == 0 {
                assert(acc0.miss == 0);
                assert(s.take(nq as int) =~= s);
                lemma_probe_sums(sv, *q, lo as int, base as int, end as int, t_n(sv, *q, 0));
                lemma_probe_sums(sv, *q, lo as int, base as int, end as int, t_h(sv, *q, 0));
                lemma_probe_sums(sv, *q, lo as int, base as int, end as int, t_n(sv, *q, 1));
                lemma_probe_sums(sv, *q, lo as int, base as int, end as int, t_h(sv, *q, 1));
            }
        }
        base = end;
        if base < hi {
            kp = kp + 64;
        }
    }
    acc
}

/// One block `[base, end)`: the counts of `[lo, base)` become those of `[lo, end)`.
proof fn lemma_probe_sums(sv: StoresView, q: Probe, lo: int, base: int, end: int, f: spec_fn(int) -> int)
    requires lo <= base <= end,
    ensures rs(sv, q, lo, end, f) == rs(sv, q, lo, base, f) + seq_sum(range_filter(base, end, p_qual(sv, q)), f),
{
    lemma_sum_range_filter(base, end, p_qual(sv, q), f);
    lemma_range_sum_split(guard(p_qual(sv, q), f), lo, base, end);
}

/// The probe of the chunks of task `t` from their masks. The task allocates its scratch buffers and its output in
/// `run`.
pub struct ProbeTask {
    pub c: Cols,
    pub q: Probe,
    pub fi: Arc<FlagIdx>,
    pub t: usize,
    pub nt: usize,
    pub nch: usize,
    pub cnt: usize,
    pub wpc: usize,
    pub qm: Arc<Vec<u64>>,
    pub sm: Arc<Vec<u64>>,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for ProbeTask {
    type Output = Vec<Counts>;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& probe_ok(self.q)
        &&& fidx_ok(&*self.fi, self.sv@)
        &&& 1 <= self.nt && self.t < self.nt && 1 <= self.nch
        &&& chunks_ok(self.t as int, self.nt as int, self.nch as int, self.cnt as int)
        &&& task_masks(self.qm@, self.sm@, self.cnt as int, self.wpc as int, self.t as int, self.nt as int, self.nch as int,
                self.sv@, self.q)
    }

    open spec fn post(&self, out: Vec<Counts>) -> bool {
        &&& out@.len() == self.cnt
        &&& forall|j: int| 0 <= j < self.cnt ==> #[trigger] chunk_counts(out@[j], self.sv@, self.q, self.fi.filt.full,
                self.nch as int, chunk_of(self.t as int, j, self.nt as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.c.nl as u64)
    }

    fn run(self) -> (r: Vec<Counts>) {
        let ProbeTask { c, q, fi, t, nt, nch, cnt, wpc, qm, sm, sv } = self;
        let mut out: Vec<Counts> = Vec::with_capacity(cnt);
        let mut bf = new_bufs();
        let n = c.nl;
        let ghost full = fi.filt.full;
        let mut j: usize = 0;
        let mut ch: usize = t;
        proof {
            assert(chunk_of(t as int, 0, nt as int) == t);
        }
        while j < cnt
            invariant
                cols_ok(c, sv@), probe_ok(q), fidx_ok(&*fi, sv@), bufs_ok(bf), n == c.nl, full == fi.filt.full,
                1 <= nt, t < nt, 1 <= nch, chunks_ok(t as int, nt as int, nch as int, cnt as int),
                task_masks(qm@, sm@, cnt as int, wpc as int, t as int, nt as int, nch as int, sv@, q),
                out@.len() == j, j <= cnt, j < cnt ==> ch == chunk_of(t as int, j as int, nt as int),
                forall|u: int| 0 <= u < j ==> #[trigger] chunk_counts(out@[u], sv@, q, full, nch as int,
                    chunk_of(t as int, u, nt as int)),
            decreases cnt - j,
        {
            proof {
                assert(chunk_of(t as int, j as int, nt as int) < nch);
                lemma_split(n as int, nch as int, ch as int);
                assert(chunk_masks(qm@, sm@, j * wpc, wpc as int, sv@, q,
                    clo(sv@, nch as int, chunk_of(t as int, j as int, nt as int)), chi(sv@, nch as int, chunk_of(t as int, j as int, nt as int))));
            }
            let lo = ch * (n / nch) + if ch < n % nch { ch } else { n % nch };
            let hi = lo + n / nch + if ch < n % nch { 1usize } else { 0usize };
            let _ql = qm.len();
            proof {
                assert(j * wpc + wpc <= cnt * wpc) by (nonlinear_arith) requires j < cnt, wpc >= 0;
                assert(qm@.len() == cnt * wpc);
            }
            let wo = j * wpc;
            let acc = probe_range(&*fi, &c, &q, &*qm, &*sm, wo, wpc, lo, hi, &mut bf, sv);
            let ghost out0 = out@;
            out.push(acc);
            proof {
                assert forall|u: int| 0 <= u < j + 1 implies #[trigger] chunk_counts(out@[u], sv@, q, full, nch as int,
                    chunk_of(t as int, u, nt as int)) by {
                    if u < j { assert(out@[u] == out0[u]); }
                }
                if j + 1 < cnt {
                    assert(chunk_of(t as int, j + 1, nt as int) == ch + nt) by (nonlinear_arith)
                        requires ch == chunk_of(t as int, j as int, nt as int);
                }
            }
            j = j + 1;
            if j < cnt {
                ch = ch + nt;
            }
        }
        out
    }
}

// ------------------------------------------------------------------------------------------------ the join path

/// The masks of every task, and the filter.
pub struct Quals {
    pub qms: Vec<Arc<Vec<u64>>>,
    pub sms: Vec<Arc<Vec<u64>>>,
    pub cnts: Vec<usize>,
}

pub open spec fn quals_ok(qs: &Quals, nt: int, nch: int, wpc: int, sv: StoresView, q: Probe) -> bool {
    &&& qs.qms@.len() == nt && qs.sms@.len() == nt && qs.cnts@.len() == nt
    &&& forall|t: int| 0 <= t < nt ==> #[trigger] chunks_ok(t, nt, nch, qs.cnts@[t] as int)
        && task_masks(qs.qms@[t]@, qs.sms@[t]@, qs.cnts@[t] as int, wpc, t, nt, nch, sv, q)
}

/// Step 4: the counts of all lineitem rows from the masks and the flag index.
fn probe_all(c: &Cols, q: &Probe, fi: Arc<FlagIdx>, qs: &Quals, nt: usize, nch: usize, wpc: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>) -> (r: Result<Counts, WorkerFailure>)
    requires
        cols_ok(*c, sv), probe_ok(*q), fidx_ok(&*fi, sv), 1 <= nt <= MAX_TASKS, 1 <= nch, nch == c.nl / CHUNK_ROWS + 1,
        quals_ok(qs, nt as int, nch as int, wpc as int, sv, *q),
    ensures
        r matches Ok(acc) ==> acc_ok2(acc, sv, *q, 0, c.nl as int) && (fi.filt.full ==> acc.miss == 0),
{
    let n = c.nl;
    let ghost full = fi.filt.full;
    let mut tasks: Vec<ProbeTask> = Vec::new();
    let mut k: usize = 0;
    while k < nt
        invariant
            cols_ok(*c, sv), probe_ok(*q), fidx_ok(&*fi, sv), n == c.nl, full == fi.filt.full,
            1 <= nt <= MAX_TASKS, k <= nt, tasks@.len() == k, 1 <= nch,
            quals_ok(qs, nt as int, nch as int, wpc as int, sv, *q),
            forall|u: int| 0 <= u < k ==> (#[trigger] tasks@[u]).pre() && tasks@[u].sv@ == sv && tasks@[u].q == *q
                && tasks@[u].t == u && tasks@[u].nt == nt && tasks@[u].nch == nch && tasks@[u].fi.filt.full == full
                && tasks@[u].cnt == qs.cnts@[u],
        decreases nt - k,
    {
        let cnt = qs.cnts[k];
        proof {
            assert(chunks_ok(k as int, nt as int, nch as int, qs.cnts@[k as int] as int));
        }
        tasks.push(ProbeTask { c: *c, q: *q, fi: Arc::clone(&fi), t: k, nt, nch, cnt, wpc, qm: Arc::clone(&qs.qms[k]),
            sm: Arc::clone(&qs.sms[k]), sv: Ghost(sv) });
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = if nt == 1 {
        let task = tasks.pop().unwrap();
        proof { assert(task == tasks0[0]); }
        let o = task.run();
        let mut v: Vec<Vec<Counts>> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        }
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|u: int| 0 <= u < nt implies #[trigger] task_out(outs0[u]@, tasks0[u].cnt as int, u, nt as int,
            nch as int, sv, *q, full) by {
            assert(tasks0[u].post(outs0[u]));
        }
    }
    let ghost cnts = Seq::new(nt as nat, |u: int| tasks0[u].cnt as int);
    Ok(merge_chunks(&outs, nt, nch, n, Ghost(cnts), Ghost(sv), Ghost(*q), Ghost(full)))
}

/// Steps 1 and 2: the masks of all chunks, and the union of the task filters (when `use_f`).
fn quals_all(c: &Cols, q: &Probe, nt: usize, nch: usize, wpc: usize, use_f: bool, nfw: usize, fmask: u64,
    dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>) -> (r: Result<(Quals, Vec<u64>, i64, i64), WorkerFailure>)
    requires
        cols_ok(*c, sv), probe_ok(*q), 1 <= nt <= MAX_TASKS, 1 <= nch, c.nl / nch + 1 <= 64 * wpc,
        nch * wpc <= usize::MAX,
        use_f ==> 1 <= nfw && (fmask >> 6u64) < nfw,
    ensures
        r matches Ok((qs, bits, kmin, kmax)) ==> quals_ok(&qs, nt as int, nch as int, wpc as int, sv, *q)
            && (use_f ==> bits@.len() == nfw)
            && (c.no > 0 ==> kmin <= kmax && keys_within(ok(sv), 0, c.no as int, kmin, kmax)),
{
    let mut tasks: Vec<QualTask> = Vec::new();
    let mut cnts: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < nt
        invariant
            cols_ok(*c, sv), probe_ok(*q), 1 <= nt <= MAX_TASKS, k <= nt, tasks@.len() == k, 1 <= nch,
            cnts@.len() == k, forall|u: int| 0 <= u < k ==> #[trigger] cnts@[u] == tasks@[u].cnt,
            c.nl / nch + 1 <= 64 * wpc, nch * wpc <= usize::MAX,
            use_f ==> 1 <= nfw && (fmask >> 6u64) < nfw,
            forall|u: int| 0 <= u < k ==> (#[trigger] tasks@[u]).pre() && tasks@[u].sv@ == sv && tasks@[u].q == *q
                && tasks@[u].t == u && tasks@[u].nt == nt && tasks@[u].nch == nch && tasks@[u].wpc == wpc
                && tasks@[u].use_f == use_f && tasks@[u].nfw == nfw
                && tasks@[u].olo == split_at(c.no as int, nt as int, u) && tasks@[u].ohi == split_at(c.no as int, nt as int, u + 1),
        decreases nt - k,
    {
        proof { lemma_split(c.no as int, nt as int, k as int); }
        let olo = k * (c.no / nt) + if k < c.no % nt { k } else { c.no % nt };
        let ohi = olo + c.no / nt + if k < c.no % nt { 1usize } else { 0usize };
        let cnt = chunk_count(k, nt, nch);
        proof {
            assert(cnt <= nch) by {
                if cnt > nch {
                    assert(chunk_of(k as int, nch as int, nt as int) < nch);
                    assert(chunk_of(k as int, nch as int, nt as int) >= nch) by (nonlinear_arith)
                        requires nt >= 1, k >= 0, nch >= 0;
                }
            }
            assert(cnt * wpc <= nch * wpc) by (nonlinear_arith) requires cnt <= nch, wpc >= 0;
        }
        tasks.push(QualTask { c: *c, q: *q, t: k, nt, nch, cnt, wpc, use_f, nfw, fmask, olo, ohi, sv: Ghost(sv) });
        cnts.push(cnt);
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let mut outs = if nt == 1 {
        let task = tasks.pop().unwrap();
        proof { assert(task == tasks0[0]); }
        let o = task.run();
        let mut v: Vec<QualOut> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        }
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|u: int| 0 <= u < nt implies #[trigger] tasks0[u].post(outs0[u]) by {}
    }
    let mut rev: Vec<QualOut> = Vec::new();
    while outs.len() > 0
        invariant
            outs@.len() + rev@.len() == nt, outs0.len() == nt, outs@ == outs0.subrange(0, outs@.len() as int),
            forall|i: int| 0 <= i < rev@.len() ==> #[trigger] rev@[i] == outs0[nt - 1 - i],
        decreases outs@.len(),
    {
        let o = outs.pop().unwrap();
        rev.push(o);
    }
    let mut qms: Vec<Arc<Vec<u64>>> = Vec::new();
    let mut sms: Vec<Arc<Vec<u64>>> = Vec::new();
    let mut fsets: Vec<Vec<u64>> = Vec::new();
    let mut kmin: i64 = 0;
    let mut kmax: i64 = 0;
    let mut t: usize = 0;
    proof { lemma_split(c.no as int, nt as int, 0); }
    while t < nt
        invariant
            1 <= nt <= MAX_TASKS, t <= nt, outs0.len() == nt, rev@.len() == nt - t,
            forall|i: int| 0 <= i < rev@.len() ==> #[trigger] rev@[i] == outs0[nt - 1 - i],
            qms@.len() == t, sms@.len() == t, cnts@.len() == nt, fsets@.len() == t,
            forall|u: int| 0 <= u < nt ==> #[trigger] cnts@[u] == tasks0[u].cnt,
            forall|u: int| 0 <= u < t ==> #[trigger] chunks_ok(u, nt as int, nch as int, cnts@[u] as int)
                && task_masks(qms@[u]@, sms@[u]@, cnts@[u] as int, wpc as int, u, nt as int, nch as int, sv, *q),
            use_f ==> forall|u: int| 0 <= u < t ==> (#[trigger] fsets@[u])@.len() == nfw,
            forall|u: int| 0 <= u < nt ==> (#[trigger] tasks0[u]).pre() && tasks0[u].sv@ == sv && tasks0[u].q == *q
                && tasks0[u].t == u && tasks0[u].nt == nt && tasks0[u].nch == nch && tasks0[u].wpc == wpc
                && tasks0[u].use_f == use_f && tasks0[u].nfw == nfw && tasks0[u].post(outs0[u])
                && tasks0[u].olo == split_at(c.no as int, nt as int, u) && tasks0[u].ohi == split_at(c.no as int, nt as int, u + 1),
            cols_ok(*c, sv),
            keys_within(ok(sv), 0, split_at(c.no as int, nt as int, t as int), kmin, kmax),
            split_at(c.no as int, nt as int, t as int) > 0 ==> kmin <= kmax,
        decreases nt - t,
    {
        proof { lemma_split(c.no as int, nt as int, t as int); }
        let o = rev.pop().unwrap();
        proof {
            assert(o == outs0[t as int]);
            assert(tasks0[t as int].post(o));
        }
        let QualOut { qm, sm, fbits, omin, omax } = o;
        let olo = t * (c.no / nt) + if t < c.no % nt { t } else { c.no % nt };
        let ohi = olo + c.no / nt + if t < c.no % nt { 1usize } else { 0usize };
        let ghost (k0, k1) = (kmin, kmax);
        if olo < ohi {
            if olo == 0 {
                kmin = omin;
                kmax = omax;
            } else {
                kmin = if omin < kmin { omin } else { kmin };
                kmax = if omax > kmax { omax } else { kmax };
            }
            proof {
                assert(keys_within(ok(sv), olo as int, ohi as int, omin, omax));
                assert forall|r: int| 0 <= r < ohi implies kmin <= #[trigger] ok(sv)[r] <= kmax by {
                    if r < olo {
                        assert(k0 <= ok(sv)[r] <= k1);
                    } else {
                        assert(omin <= ok(sv)[r] <= omax);
                    }
                }
            }
        }
        qms.push(Arc::new(qm));
        sms.push(Arc::new(sm));
        fsets.push(fbits);
        t = t + 1;
    }
    proof { lemma_split(c.no as int, nt as int, (nt - 1) as int); }
    let qs = Quals { qms, sms, cnts };
    if use_f {
        let bits = match merge_bits(fsets, nfw, nt, dispatch) {
            Ok(b) => b,
            Err(e) => { return Err(e); },
        };
        Ok((qs, bits, kmin, kmax))
    } else {
        Ok((qs, Vec::new(), kmin, kmax))
    }
}

/// The join path: the counts of all lineitem rows; `m_est` is a guess of the qualifying rows (it sizes the filter).
/// Dense keys (their range at most twice the orders rows) get direct partitions and no filter; other keys hashed
/// partitions behind the filter of the qualifying keys (when they are fewer than half the orders rows).
pub fn count_join(c: Cols, q: Probe, workers: usize, m_est: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Counts, WorkerFailure>)
    requires cols_ok(c, sv), probe_ok(q), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(acc) ==> acc_ok(acc, sv, q, 0, c.nl as int),
{
    let nt = if workers > MAX_TASKS { MAX_TASKS } else { workers };
    let n = c.nl;
    let nch = n / CHUNK_ROWS + 1;
    proof {
        assert(n < 65536 * nch) by (nonlinear_arith) requires nch == n / 65536 + 1;
        assert(n / nch < 65536) by (nonlinear_arith) requires n < 65536 * nch, nch >= 1;
    }
    let wpc = (n / nch + 1 + 63) / 64;
    proof {
        assert(nch * wpc <= usize::MAX) by (nonlinear_arith) requires nch == n / 65536 + 1, wpc == (n / nch + 1 + 63) / 64,
            n <= usize::MAX, nch >= 1;
    }
    // the filter of the qualifying keys: about 16 bits per qualifying row, at most FILTER_WORDS over all tasks; only
    // when the qualifying rows are fewer than a quarter of the orders rows and get at least 8 bits each
    let mut nfw: usize = 64;
    let cap = FILTER_WORDS / nt;
    while nfw < cap && nfw <= FILTER_WORDS / 2 && nfw * 4 < m_est
        invariant 64 <= nfw <= FILTER_WORDS, cap <= FILTER_WORDS,
        decreases FILTER_WORDS - nfw,
    {
        nfw = nfw * 2;
    }
    let use_f = m_est < c.no / 4 && nfw * 8 >= m_est;
    let fmask: u64 = (nfw as u64) * 64 - 1;
    proof {
        let x = nfw as u64;
        let fm = fmask;
        assert((fm >> 6u64) < x) by (bit_vector) requires fm == (x * 64u64 - 1u64) as u64, 64u64 <= x, x <= 0x80_0000u64;
    }
    let (qs, bits, kmin, kmax) = match quals_all(&c, &q, nt, nch, wpc, use_f, nfw, fmask, dispatch, Ghost(sv)) {
        Ok(x) => x,
        Err(e) => { return Err(e); },
    };
    // partitions: at least a power of two up to the tasks
    let mut wbits: u64 = 0;
    while wbits < 5 && (2usize << wbits) <= nt
        invariant wbits <= 5,
        decreases 5 - wbits,
    {
        wbits = wbits + 1;
    }
    let full = Arc::new(Filter { full: true, bits: Vec::new(), fmask: 0 });
    let filt = if use_f { Arc::new(Filter { full: false, bits, fmask }) } else { Arc::clone(&full) };
    // dense keys: direct partitions; other keys: hashed partitions
    let mut pf = choose_pf(false, 0, 0, if use_f { m_est * 2 } else { c.no }, wbits, Ghost(ok(sv)));
    let mut w: usize = 0;
    if c.no > 0 && (kmax as i128) - (kmin as i128) < 2 * (c.no as i128) && !use_f {
        let pd = choose_pf(true, kmin, kmax, c.no, wbits, Ghost(ok(sv)));
        if pd.direct {
            if let Some(w2) = pow2_usize(pd.shift) {
                proof { lemma_wmask(pd.shift); }
                pf = pd;
                w = w2;
            }
        }
    }
    let fi = match build_fidx(c, Arc::clone(&filt), pf, w, nt, dispatch, Ghost(sv)) {
        Ok(h) => h,
        Err(e) => { return Err(e); },
    };
    let acc = match probe_all(&c, &q, Arc::new(fi), &qs, nt, nch, wpc, dispatch, Ghost(sv)) {
        Ok(a) => a,
        Err(e) => { return Err(e); },
    };
    if acc.miss == 0 {
        return Ok(acc);
    }
    // a key the filter does not pass: the index of every orders row answers every key
    let fi = match build_fidx(c, full, pf, w, nt, dispatch, Ghost(sv)) {
        Ok(h) => h,
        Err(e) => { return Err(e); },
    };
    match probe_all(&c, &q, Arc::new(fi), &qs, nt, nch, wpc, dispatch, Ghost(sv)) {
        Ok(a) => Ok(a),
        Err(e) => Err(e),
    }
}

/// Words of all task filters together: 64 MB.
pub const FILTER_WORDS: usize = 0x80_0000;

} // verus!
