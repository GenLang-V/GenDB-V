//! Phase 1 of the counting path: one task per range of orders rows `lo..hi`, in two passes.
//! 1. `mark_range`: in blocks of `BLOCK` rows, the rows that do NOT pass `o_comment NOT LIKE $1` (the LIKE is true)
//!    set their bit in the task's bitmap (`bits_ok`: bit `x - lo` of `bits` for row `x`). With a segment matcher
//!    (`SegM`: the segments of `%s1%...%sk%`, or the literal runs of another pattern as a filter) the windowed byte
//!    scan (`text_rows::match_flags`) decides every row that lacks them and, for a segment pattern, every ASCII
//!    row; the other rows, and every row without a segment matcher, are decided by `LIKE` on that row
//!    alone over its characters (`like_row`, `common::like_text`). A row whose `LIKE` raises stops the task.
//! 2. `scatter_range`: one pass over `o_custkey` appends the slot of every counted row's key (`key - base` with
//!    dense slots, the customer row found in the hash tables with hashed slots; a key without a slot below `c.nr`
//!    is skipped) to the bucket of that slot: bucket `slot / SPAN`, stored as `slot % SPAN` (u16). Keeping the
//!    scatter out of the byte scan keeps its write streams in the first-level cache.
//!
//! Layout of a task's output (`layout_ok`): one `u16` buffer, bucket `b` is `buf[st[b] .. pos[b]]` with room up to
//! `st[b + 1]`. The first try gives every bucket the same room (`uniform_layout`, 1.25 times the even share); when a
//! bucket overflows (rows clustered by customer, skewed customers) the task counts its rows per bucket and scatters
//! again into exact regions (`exact_layout`). The contract (`bucket_ok`): every entry of bucket `b` is a slot
//! `b * SPAN + entry` below `nr`, and for every slot `i` the number of copies of `i % SPAN` in bucket `i / SPAN` is the
//! number of counted rows of the task's range with slot `i` (`crange`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::exec::fns::like::{ETok, view_toks};
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::common::segments::*;
use crate::agent::common::text_rows::*;
use crate::agent::common::like_text::*;
use crate::agent::common::like_kmp::*;
use crate::agent::common::zeroed::*;
use crate::agent::common::runs::filter_ok;
use crate::agent::common::runs::lemma_filter_row;
use crate::agent::common::segments::lemma_like_segments_any;
use crate::agent::tables::Cols;
use crate::agent::keys::*;

verus! {

/// Rows per block of the scan (the flags of one block stay in the first-level cache).
pub const BLOCK: usize = 4096;

/// Slots per bucket (a bucket entry is the slot's offset in its bucket, a `u16`).
pub const SPAN: usize = 65536;

// ------------------------------------------------------------------------------------------------ the count spec

/// The shape of the columns a task reads: well-formed comment offsets, one customer key per row.
pub open spec fn cols_wf(c: Cols) -> bool {
    &&& offs_wf(c.offs@, c.no as int, c.nbytes as int)
    &&& c.nbytes as int == c.bytes@.len()
    &&& c.ock@.len() == c.no
    &&& c.cck@.len() == c.nc
}

/// `o_comment LIKE $1` (pattern bytes `pat`) on orders row `j`.
pub open spec fn like_row_val(c: Cols, pat: Seq<u8>, j: int) -> Result<Val, SqlError> {
    like_of(val(c.offs@, c.bytes@, j), pat)
}

/// Orders row `j` passes `o_comment NOT LIKE $1`.
pub open spec fn counted_row(c: Cols, pat: Seq<u8>, j: int) -> bool {
    like_row_val(c, pat, j) == Ok::<Val, SqlError>(Val::Bool(false))
}

/// Orders row `j`'s `LIKE` does not raise.
pub open spec fn like_ok_row(c: Cols, pat: Seq<u8>, j: int) -> bool {
    like_row_val(c, pat, j) is Ok
}

/// The slot orders row `j` counts for: `o_custkey - base` when the row is counted and the slot is below `c.nr`,
/// else -1.
pub open spec fn kidx(c: Cols, pat: Seq<u8>, sm: Slots, j: int) -> int {
    let k = slot_of(sm, c.ock@[j]);
    if counted_row(c, pat, j) && 0 <= k < c.nr { k } else { -1 }
}

/// Number of orders rows in `[lo, hi)` counting for slot `i`.
pub open spec fn crange(c: Cols, pat: Seq<u8>, sm: Slots, i: int, lo: int, hi: int) -> nat
    decreases hi - lo,
{
    if hi <= lo { 0 } else { crange(c, pat, sm, i, lo, hi - 1) + if kidx(c, pat, sm, hi - 1) == i { 1nat } else { 0nat } }
}

/// The bucket of slot `i`, and its entry in that bucket.
pub open spec fn bucket(i: int) -> int { i / (SPAN as int) }
pub open spec fn boff(i: int) -> int { i % (SPAN as int) }

/// Number of copies of `x` in `s`.
pub open spec fn occ_of(s: Seq<u16>, x: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { occ_of(s.drop_last(), x) + if s.last() as int == x { 1nat } else { 0nat } }
}

/// Bucket `b` of a task's buffer.
pub open spec fn region(buf: Seq<u16>, st: Seq<usize>, pos: Seq<usize>, b: int) -> Seq<u16> {
    buf.subrange(st[b] as int, pos[b] as int)
}

/// Bucket `b` fills `st[b] .. pos[b]` and may grow up to `st[b + 1]`; the last room ends inside the buffer.
pub open spec fn layout_ok(blen: int, st: Seq<usize>, pos: Seq<usize>, nb: int) -> bool {
    &&& nb >= 1 && st.len() == nb + 1 && pos.len() == nb
    &&& forall|b: int| 0 <= b < nb ==> st[b] <= #[trigger] pos[b] <= st[b + 1]
    &&& st[nb] as int <= blen
}

/// A task's buckets hold its counting rows `[lo, hi)`.
pub open spec fn bucket_ok(c: Cols, pat: Seq<u8>, sm: Slots, nb: int, buf: Seq<u16>, st: Seq<usize>, pos: Seq<usize>,
    lo: int, hi: int) -> bool
{
    &&& layout_ok(buf.len() as int, st, pos, nb)
    &&& forall|b: int, s: int| #![trigger buf[s], pos[b]] 0 <= b < nb && st[b] <= s < pos[b] ==>
            b * (SPAN as int) + (buf[s] as int) < c.nr
    &&& forall|i: int| 0 <= i < c.nr ==> #[trigger] occ_of(region(buf, st, pos, bucket(i)), boff(i))
            == crange(c, pat, sm, i, lo, hi)
}

// ------------------------------------------------------------------------------------------------ lemmas

/// One more row of the range.
proof fn lemma_crange_step(c: Cols, pat: Seq<u8>, sm: Slots, i: int, lo: int, x: int)
    requires lo <= x,
    ensures crange(c, pat, sm, i, lo, x + 1) == crange(c, pat, sm, i, lo, x) + if kidx(c, pat, sm, x) == i { 1nat } else { 0nat },
{
}

/// Pushing `e` counts one more copy of `e`.
proof fn lemma_occ_push(s: Seq<u16>, e: u16, x: int)
    ensures occ_of(s.push(e), x) == occ_of(s, x) + if e as int == x { 1nat } else { 0nat },
{
    assert(s.push(e).drop_last() =~= s);
}

/// A slot is its bucket and entry.
pub proof fn lemma_bucket(i: int)
    requires i >= 0,
    ensures i == bucket(i) * (SPAN as int) + boff(i), 0 <= boff(i) < SPAN, bucket(i) >= 0,
{
}

/// Two slots with the same bucket and entry are equal.
proof fn lemma_bucket_eq(i: int, k: int)
    requires i >= 0, k >= 0, bucket(i) == bucket(k), boff(i) == boff(k),
    ensures i == k,
{
    lemma_bucket(i);
    lemma_bucket(k);
}

/// The room starts do not decrease.
pub proof fn lemma_st_mono(st: Seq<usize>, pos: Seq<usize>, nb: int, a: int, b: int)
    requires
        st.len() == nb + 1, pos.len() == nb, 0 <= a <= b <= nb,
        forall|x: int| 0 <= x < nb ==> st[x] <= #[trigger] pos[x] <= st[x + 1],
    ensures st[a] <= st[b],
    decreases b - a,
{
    if a < b {
        lemma_st_mono(st, pos, nb, a, b - 1);
        assert(st[b - 1] <= pos[b - 1] <= st[b]);
    }
}

/// Region `b` has `pos[b] - st[b]` entries, entry `s` at slot `st[b] + s`.
pub proof fn lemma_region(buf: Seq<u16>, st: Seq<usize>, pos: Seq<usize>, nb: int, b: int)
    requires layout_ok(buf.len() as int, st, pos, nb), 0 <= b < nb,
    ensures
        st[b] <= pos[b] <= st[b + 1] <= buf.len(),
        region(buf, st, pos, b).len() == pos[b] - st[b],
        forall|s: int| 0 <= s < pos[b] - st[b] ==> #[trigger] region(buf, st, pos, b)[s] == buf[st[b] + s],
{
    assert(st[b] <= pos[b] <= st[b + 1]);
    lemma_st_mono(st, pos, nb, b + 1, nb);
}

/// Splitting a 64-bit slot into bucket and entry with a shift and a mask.
proof fn lemma_split_bits(k: u64)
    ensures (k >> 16u64) as int == bucket(k as int), (k & 0xffffu64) as int == boff(k as int),
{
    assert((k >> 16u64) == k / 65536u64 && (k & 0xffffu64) == k % 65536u64) by (bit_vector);
}

/// Slot `v` appended to its bucket: that bucket counts one more copy of it, every other count and the layout stay.
proof fn lemma_push_slot(c: Cols, nb: int, buf: Seq<u16>, st: Seq<usize>, pos: Seq<usize>, buf2: Seq<u16>,
    pos2: Seq<usize>, v: int)
    requires
        layout_ok(buf.len() as int, st, pos, nb),
        forall|b: int, s: int| #![trigger buf[s], pos[b]] 0 <= b < nb && st[b] <= s < pos[b] ==>
            b * (SPAN as int) + (buf[s] as int) < c.nr,
        forall|i: int| 0 <= i < c.nr ==> bucket(i) < nb,
        0 <= v < c.nr, pos[bucket(v)] < st[bucket(v) + 1],
        buf2 == buf.update(pos[bucket(v)] as int, boff(v) as u16),
        pos2 == pos.update(bucket(v), (pos[bucket(v)] + 1) as usize),
    ensures
        layout_ok(buf2.len() as int, st, pos2, nb),
        forall|b: int, s: int| #![trigger buf2[s], pos2[b]] 0 <= b < nb && st[b] <= s < pos2[b] ==>
            b * (SPAN as int) + (buf2[s] as int) < c.nr,
        forall|i: int| 0 <= i < c.nr ==> #[trigger] occ_of(region(buf2, st, pos2, bucket(i)), boff(i))
            == occ_of(region(buf, st, pos, bucket(i)), boff(i)) + if i == v { 1nat } else { 0nat },
{
    let k = v;
    let b = bucket(k);
    let f = pos[b] as int;
    lemma_bucket(k);
    lemma_region(buf, st, pos, nb, b);
    assert(pos2[b] as int == f + 1);
    assert(layout_ok(buf2.len() as int, st, pos2, nb)) by {
        assert forall|b2: int| 0 <= b2 < nb implies st[b2] <= #[trigger] pos2[b2] <= st[b2 + 1] by {
            if b2 != b { assert(pos2[b2] == pos[b2]); }
        }
    }
    // region b gains the entry; the other regions keep theirs
    assert forall|b2: int| 0 <= b2 < nb implies #[trigger] region(buf2, st, pos2, b2)
        == if b2 == b { region(buf, st, pos, b).push(boff(k) as u16) } else { region(buf, st, pos, b2) } by {
        lemma_region(buf, st, pos, nb, b2);
        if b2 == b {
            let r2 = region(buf2, st, pos2, b);
            let r1 = region(buf, st, pos, b).push(boff(k) as u16);
            assert(r2.len() == r1.len());
            assert forall|t: int| 0 <= t < r2.len() implies r2[t] == r1[t] by {}
            assert(r2 =~= r1);
        } else {
            let r2 = region(buf2, st, pos2, b2);
            let r1 = region(buf, st, pos, b2);
            assert(pos2[b2] == pos[b2]);
            if b2 < b {
                lemma_st_mono(st, pos, nb, b2 + 1, b);
            } else {
                lemma_st_mono(st, pos, nb, b + 1, b2);
            }
            assert(r2.len() == r1.len());
            assert forall|t: int| 0 <= t < r2.len() implies r2[t] == r1[t] by {
                assert(st[b2] + t != f);
            }
            assert(r2 =~= r1);
        }
    }
    assert forall|i: int| 0 <= i < c.nr implies #[trigger] occ_of(region(buf2, st, pos2, bucket(i)), boff(i))
        == occ_of(region(buf, st, pos, bucket(i)), boff(i)) + if i == v { 1nat } else { 0nat } by {
        lemma_bucket(i);
        if bucket(i) == b {
            lemma_occ_push(region(buf, st, pos, b), boff(k) as u16, boff(i));
            if boff(i) == boff(k) { lemma_bucket_eq(i, k); }
        } else {
            assert(i != k);
        }
    }
    assert forall|b2: int, s: int| #![trigger buf2[s], pos2[b2]] 0 <= b2 < nb && st[b2] <= s < pos2[b2] implies
        b2 * (SPAN as int) + (buf2[s] as int) < c.nr by {
        lemma_region(buf, st, pos, nb, b2);
        if b2 == b && s == f {
        } else if b2 == b {
            assert(buf2[s] == buf[s] && s < pos[b2]);
        } else {
            if b2 < b { lemma_st_mono(st, pos, nb, b2 + 1, b); } else { lemma_st_mono(st, pos, nb, b + 1, b2); }
            assert(buf2[s] == buf[s] && pos2[b2] == pos[b2]);
        }
    }
}

/// One row `x` of the scatter: the buckets of `[lo, x)` with row `x`'s slot appended (when it counts) hold
/// `[lo, x + 1)`.
proof fn lemma_scatter_row(c: Cols, pat: Seq<u8>, sm: Slots, nb: int, buf: Seq<u16>, st: Seq<usize>, pos: Seq<usize>,
    buf2: Seq<u16>, pos2: Seq<usize>, lo: int, x: int)
    requires
        bucket_ok(c, pat, sm, nb, buf, st, pos, lo, x), lo <= x,
        forall|i: int| 0 <= i < c.nr ==> bucket(i) < nb,
        kidx(c, pat, sm, x) == -1 ==> buf2 == buf && pos2 == pos,
        kidx(c, pat, sm, x) >= 0 ==> ({
            let k = kidx(c, pat, sm, x);
            let b = bucket(k);
            &&& pos[b] < st[b + 1]
            &&& buf2 == buf.update(pos[b] as int, boff(k) as u16)
            &&& pos2 == pos.update(b, (pos[b] + 1) as usize)
        }),
    ensures bucket_ok(c, pat, sm, nb, buf2, st, pos2, lo, x + 1),
{
    let k = kidx(c, pat, sm, x);
    if k >= 0 {
        lemma_push_slot(c, nb, buf, st, pos, buf2, pos2, k);
    }
    assert forall|i: int| 0 <= i < c.nr implies #[trigger] occ_of(region(buf2, st, pos2, bucket(i)), boff(i))
        == crange(c, pat, sm, i, lo, x + 1) by {
        lemma_crange_step(c, pat, sm, i, lo, x);
    }
}

/// Empty regions hold the empty row range.
proof fn lemma_buckets_empty(c: Cols, pat: Seq<u8>, sm: Slots, nb: int, buf: Seq<u16>, st: Seq<usize>, pos: Seq<usize>,
    lo: int)
    requires
        layout_ok(buf.len() as int, st, pos, nb),
        forall|b: int| 0 <= b < nb ==> #[trigger] pos[b] == st[b],
        forall|i: int| 0 <= i < c.nr ==> bucket(i) < nb,
    ensures bucket_ok(c, pat, sm, nb, buf, st, pos, lo, lo),
{
    assert forall|i: int| 0 <= i < c.nr implies #[trigger] occ_of(region(buf, st, pos, bucket(i)), boff(i))
        == crange(c, pat, sm, i, lo, lo) by {
        lemma_bucket(i);
        lemma_region(buf, st, pos, nb, bucket(i));
        assert(region(buf, st, pos, bucket(i)).len() == 0);
    }
}

// ------------------------------------------------------------------------------------------------ the match bitmap

/// Bit `i` of a bitmap of `u64` words (bit `i % 64` of word `i / 64`).
pub open spec fn bit_of(bits: Seq<u64>, i: int) -> bool {
    (bits[i / 64] >> ((i % 64) as u64)) & 1u64 == 1u64
}

/// The bitmap of a task's rows `lo..` up to row `x`: bit `y - lo` says whether row `y < x` is NOT counted, and every
/// bit from `x - lo` on is clear.
pub open spec fn bits_ok(c: Cols, pat: Seq<u8>, bits: Seq<u64>, lo: int, x: int) -> bool {
    &&& lo <= x <= lo + 64 * bits.len()
    &&& forall|y: int| lo <= y < x ==> #[trigger] bit_of(bits, y - lo) == !counted_row(c, pat, y)
    &&& forall|i: int| x - lo <= i < 64 * bits.len() ==> !#[trigger] bit_of(bits, i)
}

/// Setting bit `k` of a word: bit `k` is set, every other bit keeps its value.
proof fn lemma_set_bit(a: u64, k: u64, j: u64)
    requires k < 64, j < 64,
    ensures ((a | (1u64 << k)) >> j) & 1u64 == (if j == k { 1u64 } else { (a >> j) & 1u64 }),
{
    assert(((a | (1u64 << k)) >> j) & 1u64 == (if j == k { 1u64 } else { (a >> j) & 1u64 })) by (bit_vector)
        requires k < 64, j < 64;
}

/// A bit of a word is 0 or 1.
proof fn lemma_bit_01(a: u64, j: u64)
    ensures (a >> j) & 1u64 == 0u64 || (a >> j) & 1u64 == 1u64,
{
    assert((a >> j) & 1u64 == 0u64 || (a >> j) & 1u64 == 1u64) by (bit_vector);
}

/// A zero word has no bit set.
proof fn lemma_zero_bit(j: u64)
    ensures (0u64 >> j) & 1u64 == 0u64,
{
    assert((0u64 >> j) & 1u64 == 0u64) by (bit_vector);
}

/// A word index and bit index of `i` (`i` below `64 * len`).
proof fn lemma_word(i: int, len: int)
    requires 0 <= i < 64 * len,
    ensures 0 <= i / 64 < len, 0 <= i % 64 < 64, i == 64 * (i / 64) + i % 64,
{
}

/// Setting bit `i` of a bitmap: bit `i` is set, every other bit keeps its value.
proof fn lemma_set_bit_of(bits: Seq<u64>, i: int)
    requires 0 <= i < 64 * bits.len(),
    ensures ({
        let w = i / 64;
        let bits2 = bits.update(w, bits[w] | (1u64 << ((i % 64) as u64)));
        &&& bit_of(bits2, i)
        &&& forall|i2: int| 0 <= i2 < 64 * bits.len() && i2 != i ==> #[trigger] bit_of(bits2, i2) == bit_of(bits, i2)
    }),
{
    let w = i / 64;
    let k = (i % 64) as u64;
    let bits2 = bits.update(w, bits[w] | (1u64 << k));
    lemma_word(i, bits.len() as int);
    lemma_set_bit(bits[w], k, k);
    assert forall|i2: int| 0 <= i2 < 64 * bits.len() && i2 != i implies #[trigger] bit_of(bits2, i2) == bit_of(bits, i2) by {
        lemma_word(i2, bits.len() as int);
        if i2 / 64 == w {
            lemma_set_bit(bits[w], k, (i2 % 64) as u64);
        }
    }
}

/// A zeroed bitmap is `bits_ok` with no row yet.
proof fn lemma_bits_empty(c: Cols, pat: Seq<u8>, bits: Seq<u64>, lo: int)
    requires forall|w: int| 0 <= w < bits.len() ==> #[trigger] bits[w] == 0u64,
    ensures bits_ok(c, pat, bits, lo, lo),
{
    assert forall|i: int| 0 <= i < 64 * bits.len() implies !#[trigger] bit_of(bits, i) by {
        lemma_word(i, bits.len() as int);
        lemma_zero_bit((i % 64) as u64);
    }
}

// ------------------------------------------------------------------------------------------------ deciding rows

/// The segment matcher of a pattern: the segments and the scan's filter literal. `exact`: the pattern is
/// `%s1%...%sk%` and the segments decide it; otherwise the one segment is a required literal of the pattern
/// (`runs::filter_ok`) and decides only the rows without it.
pub struct SegM {
    pub segs: Arc<Segs>,
    pub gram: Gram,
    pub exact: bool,
}

/// `m` (when present) decides the pattern `pat` (or its rows without a required literal): its segments are `ss`, its
/// filter literal `g`.
pub open spec fn matcher_ok(m: Option<SegM>, pat: Seq<u8>, ss: Seq<Seq<u8>>, g: Seq<u8>) -> bool {
    match m {
        Some(sm) => segs_view_ok(&*sm.segs, ss) && gram_view_ok(sm.gram, ss, g)
            && (if sm.exact { seg_pattern(ss) == pat } else { filter_ok(pat, ss) }),
        None => true,
    }
}

/// The `LIKE` on orders row `x` alone (`common::like_text` over the row's bytes): `(true, skip)` with `skip` exactly
/// when the row is not counted, or `(false, _)` when its `LIKE` raises.
fn like_row(c: &Cols, x: usize, toks: &Vec<ETok>, kp: &Kmp, Ghost(pat): Ghost<Seq<u8>>) -> (r: (bool, bool))
    requires cols_wf(*c), x < c.no, view_toks(toks@) == toks_of(pat), kmp_ok(view_toks(toks@), *kp),
    ensures
        r.0 ==> like_ok_row(*c, pat, x as int) && r.1 == !counted_row(*c, pat, x as int),
        !r.0 ==> !like_ok_row(*c, pat, x as int),
{
    proof { assert(0 <= c.offs@[x as int] <= c.offs@[x + 1] <= c.nbytes); }
    let a = c.offs[x] as usize;
    let e = c.offs[x + 1] as usize;
    match like_text(c.bytes, a, e, toks, kp, Ghost(pat)) {
        Ok(m) => (true, m),
        Err(_) => (false, true),
    }
}

/// Zero every flag of a block.
fn zero_flags(flags: &mut Vec<u8>, n: usize)
    requires old(flags)@.len() == n,
    ensures final(flags)@.len() == n, forall|i: int| 0 <= i < n ==> #[trigger] final(flags)@[i] == 0u8,
    no_unwind
{
    let mut z: usize = 0;
    while z < n
        invariant z <= n, flags@.len() == n, forall|i: int| 0 <= i < z ==> #[trigger] flags@[i] == 0u8,
        decreases n - z,
    {
        flags[z] = 0u8;
        z = z + 1;
    }
}

/// An ASCII row with a segment matcher: the byte-level match is the `LIKE`.
proof fn lemma_ascii_row(c: Cols, pat: Seq<u8>, ss: Seq<Seq<u8>>, x: int)
    requires cols_wf(c), 0 <= x < c.no, segs_ok(ss), seg_pattern(ss) == pat, ascii(val(c.offs@, c.bytes@, x)),
    ensures
        like_ok_row(c, pat, x),
        counted_row(c, pat, x) == !row_match(c.offs@, c.bytes@, ss, x),
{
    lemma_like_segments(val(c.offs@, c.bytes@, x), ss);
}

/// One block `b0..b1` of a task's rows `lo..`: the rows that are not counted set their bits. `false` when a row's
/// `LIKE` raises.
fn mark_block(c: &Cols, m: &Option<SegM>, toks: &Vec<ETok>, kp: &Kmp, flags: &mut Vec<u8>, bits: &mut Vec<u64>, lo: usize,
    b0: usize, b1: usize, Ghost(pat): Ghost<Seq<u8>>, Ghost(ss): Ghost<Seq<Seq<u8>>>, Ghost(g): Ghost<Seq<u8>>) -> (ok: bool)
    requires
        cols_wf(*c), matcher_ok(*m, pat, ss, g), view_toks(toks@) == toks_of(pat), kmp_ok(view_toks(toks@), *kp),
        lo <= b0 < b1 <= c.no, b1 - b0 <= BLOCK, old(flags)@.len() == BLOCK,
        bits_ok(*c, pat, old(bits)@, lo as int, b0 as int), b1 <= lo + 64 * old(bits)@.len(),
    ensures
        final(flags)@.len() == BLOCK, final(bits)@.len() == old(bits)@.len(),
        ok ==> bits_ok(*c, pat, final(bits)@, lo as int, b1 as int),
        ok ==> forall|x: int| b0 <= x < b1 ==> #[trigger] like_ok_row(*c, pat, x),
{
    proof {
        assert(c.no >= 1);
        lemma_offs_mono(c.offs@, c.no as int, c.nbytes as int, b0 as int, b1 as int);
    }
    // `all_ascii`: every row of the block is ASCII and the segment matcher has flagged it
    let mut all_ascii = false;
    let mut exact = false;
    match m {
        Some(sm) => {
            exact = sm.exact;
            zero_flags(flags, BLOCK);
            match_flags(c.offs, c.bytes, c.nbytes, c.no, b0, b1, &*sm.segs, &sm.gram, flags, Ghost(g), Ghost(ss));
            let a = or_range(c.bytes, c.offs[b0] as usize, c.offs[b1] as usize);
            if a < 0x80u8 {
                proof { lemma_rows_ascii(c.offs@, c.bytes@, c.no as int, b0 as int, b1 as int); }
                all_ascii = true;
            }
        },
        None => {},
    }
    let has = m.is_some();
    let ghost nw = bits@.len();
    let mut x = b0;
    while x < b1
        invariant
            cols_wf(*c), matcher_ok(*m, pat, ss, g), view_toks(toks@) == toks_of(pat), kmp_ok(view_toks(toks@), *kp),
            lo <= b0 <= x <= b1 <= c.no, b1 - b0 <= BLOCK, flags@.len() == BLOCK, bits@.len() == nw,
            nw == old(bits)@.len(), b1 <= lo + 64 * nw, has == m is Some,
            m is Some ==> exact == m->Some_0.exact,
            m is Some ==> forall|y: int| b0 <= y < b1 ==> (#[trigger] flags@[y - b0] != 0u8) == row_match(c.offs@, c.bytes@, ss, y),
            all_ascii ==> m is Some && forall|y: int| b0 <= y < b1 ==> #[trigger] ascii(val(c.offs@, c.bytes@, y)),
            bits_ok(*c, pat, bits@, lo as int, x as int),
            forall|y: int| b0 <= y < x ==> #[trigger] like_ok_row(*c, pat, y),
        decreases b1 - x,
    {
        let skip: bool;
        proof { assert(0 <= c.offs@[x as int] <= c.offs@[x + 1] <= c.nbytes); }
        if all_ascii && exact {
            // an ASCII block of a pattern `%s1%...%sk%`: the segments decide
            proof { lemma_ascii_row(*c, pat, ss, x as int); }
            skip = flags[x - b0] != 0u8;
        } else if has && flags[x - b0] == 0u8 {
            // the segments (or the required literal) do not occur in the row's bytes: `LIKE` is false
            proof {
                if exact {
                    lemma_like_segments_any(val(c.offs@, c.bytes@, x as int), ss);
                } else {
                    lemma_filter_row(val(c.offs@, c.bytes@, x as int), pat, ss);
                }
            }
            skip = false;
        } else if has && exact && (all_ascii || or_range(c.bytes, c.offs[x] as usize, c.offs[x + 1] as usize) < 0x80u8) {
            // an ASCII row holding the segments: `LIKE` is true
            proof {
                assert(ascii(val(c.offs@, c.bytes@, x as int))) by {
                    if !all_ascii {
                        let v = val(c.offs@, c.bytes@, x as int);
                        assert forall|i: int| 0 <= i < v.len() implies #[trigger] v[i] < 0x80u8 by {
                            assert(v[i] == c.bytes@[c.offs@[x as int] + i]);
                        }
                    }
                }
                lemma_ascii_row(*c, pat, ss, x as int);
            }
            skip = true;
        } else {
            let (lok, s) = like_row(c, x, toks, kp, Ghost(pat));
            if !lok {
                return false;
            }
            skip = s;
        }
        let i = x - lo;
        if skip {
            proof { lemma_set_bit_of(bits@, i as int); lemma_word(i as int, nw as int); }
            let w = i / 64;
            let k = (i % 64) as u64;
            bits[w] = bits[w] | (1u64 << k);
            proof {
                assert forall|y: int| lo <= y < x + 1 implies #[trigger] bit_of(bits@, y - lo) == !counted_row(*c, pat, y) by {
                    if y < x { assert(y - lo != i); }
                }
            }
        } else {
            proof { assert(!bit_of(bits@, i as int)); }
        }
        x = x + 1;
    }
    true
}

/// The blocks of rows `lo..hi`: the bitmap of the rows that are not counted, or `(false, b0)` when a row of the block
/// starting at `b0` raises.
fn mark_range(c: &Cols, m: &Option<SegM>, toks: &Vec<ETok>, kp: &Kmp, flags: &mut Vec<u8>, bits: &mut Vec<u64>, lo: usize,
    hi: usize, Ghost(pat): Ghost<Seq<u8>>, Ghost(ss): Ghost<Seq<Seq<u8>>>, Ghost(g): Ghost<Seq<u8>>) -> (r: (bool, usize))
    requires
        cols_wf(*c), matcher_ok(*m, pat, ss, g), view_toks(toks@) == toks_of(pat), kmp_ok(view_toks(toks@), *kp),
        lo <= hi <= c.no, old(flags)@.len() == BLOCK,
        bits_ok(*c, pat, old(bits)@, lo as int, lo as int), hi <= lo + 64 * old(bits)@.len(),
    ensures
        final(bits)@.len() == old(bits)@.len(),
        r.0 ==> bits_ok(*c, pat, final(bits)@, lo as int, hi as int),
        r.0 ==> forall|x: int| lo <= x < hi ==> #[trigger] like_ok_row(*c, pat, x),
        !r.0 ==> lo <= r.1 < hi,
{
    let ghost nw = bits@.len();
    let mut b0 = lo;
    while b0 < hi
        invariant
            cols_wf(*c), matcher_ok(*m, pat, ss, g), view_toks(toks@) == toks_of(pat), kmp_ok(view_toks(toks@), *kp),
            lo <= b0 <= hi <= c.no, flags@.len() == BLOCK, bits@.len() == nw, nw == old(bits)@.len(),
            hi <= lo + 64 * nw,
            bits_ok(*c, pat, bits@, lo as int, b0 as int),
            forall|x: int| lo <= x < b0 ==> #[trigger] like_ok_row(*c, pat, x),
        decreases hi - b0,
    {
        let b1 = if hi - b0 > BLOCK { b0 + BLOCK } else { hi };
        if !mark_block(c, m, toks, kp, flags, bits, lo, b0, b1, Ghost(pat), Ghost(ss), Ghost(g)) {
            return (false, b0);
        }
        b0 = b1;
    }
    (true, 0)
}

/// The first row of `a..b` whose `LIKE` raises, or `usize::MAX` when there is none.
fn find_raise(c: &Cols, toks: &Vec<ETok>, kp: &Kmp, a: usize, b: usize, Ghost(pat): Ghost<Seq<u8>>) -> (x: usize)
    requires cols_wf(*c), a <= b <= c.no, view_toks(toks@) == toks_of(pat), kmp_ok(view_toks(toks@), *kp),
    ensures x < usize::MAX ==> a <= x < b && !like_ok_row(*c, pat, x as int),
{
    let mut x = a;
    while x < b
        invariant cols_wf(*c), a <= x <= b, b <= c.no, view_toks(toks@) == toks_of(pat), kmp_ok(view_toks(toks@), *kp),
        decreases b - x,
    {
        let (lok, _skip) = like_row(c, x, toks, kp, Ghost(pat));
        if !lok {
            return x;
        }
        x = x + 1;
    }
    usize::MAX
}


// ------------------------------------------------------------------------------------------------ the scatter

/// The facts of the slots shared by every task: `nb` buckets cover the `c.nr` slots `base, base + 1, ...`.
pub open spec fn slots_ok(c: Cols, sm: Slots, nb: usize) -> bool {
    &&& 1 <= nb <= SPAN && c.nr <= u32::MAX
    &&& slots_wf(sm, c.nr as int)
    &&& forall|i: int| 0 <= i < c.nr ==> bucket(i) < nb
}

/// `v` is the slot row `x` counts for (`kidx`) when below `nr`; at or above `nr` the row counts for no slot.
pub open spec fn slot_val_ok(c: Cols, pat: Seq<u8>, sm: Slots, x: int, v: u64) -> bool {
    &&& (v as int) < c.nr ==> kidx(c, pat, sm, x) == v as int
    &&& (v as int) >= c.nr ==> kidx(c, pat, sm, x) == -1
}

/// `v` is `PENDING` for a counted row, or the row's slot value.
pub open spec fn pend_or_ok(c: Cols, pat: Seq<u8>, sm: Slots, x: int, v: u64) -> bool {
    if v == PENDING { counted_row(c, pat, x) } else { slot_val_ok(c, pat, sm, x, v) }
}

/// Rows per block of slot lookups.
pub const SBLOCK: usize = 64;

/// The slots of rows `x0..x1` (at most `SBLOCK`) into `sl[0 .. x1 - x0]`: first every row's first probe (their
/// loads are independent), then the probes that must go on.
fn block_slots(c: &Cols, sm: &Slots, nb: usize, bits: &Vec<u64>, lo: usize, hi: usize, x0: usize, x1: usize,
    sl: &mut Vec<u64>, Ghost(pat): Ghost<Seq<u8>>)
    requires
        cols_wf(*c), slots_ok(*c, *sm, nb), c.nr >= 1,
        lo <= x0 <= x1 <= hi <= c.no, x1 - x0 <= old(sl)@.len(), bits_ok(*c, pat, bits@, lo as int, hi as int),
    ensures
        final(sl)@.len() == old(sl)@.len(),
        forall|j: int| 0 <= j < x1 - x0 ==> #[trigger] slot_val_ok(*c, pat, *sm, x0 + j, final(sl)@[j]),
    no_unwind
{
    let nr = c.nr;
    let ghost nw = bits@.len();
    let n = x1 - x0;
    let mut j: usize = 0;
    while j < n
        invariant
            cols_wf(*c), slots_ok(*c, *sm, nb), nr == c.nr, nr >= 1, n == x1 - x0, j <= n,
            lo <= x0 <= x1 <= hi <= c.no, n <= sl@.len(), sl@.len() == old(sl)@.len(),
            bits@.len() == nw, bits_ok(*c, pat, bits@, lo as int, hi as int),
            forall|j2: int| 0 <= j2 < j ==> #[trigger] pend_or_ok(*c, pat, *sm, x0 + j2, sl@[j2]),
        decreases n - j,
    {
        let x = x0 + j;
        let i = x - lo;
        proof { lemma_word(i as int, nw as int); }
        let m = (bits[i / 64] >> ((i % 64) as u64)) & 1u64;
        proof {
            lemma_bit_01(bits@[(i / 64) as int], (i % 64) as u64);
            assert(bit_of(bits@, x - lo) == !counted_row(*c, pat, x as int));
        }
        let v = if m == 0u64 { first_probe(sm, nr, c.ock[x]) } else { u64::MAX };
        let ghost s0 = sl@;
        sl[j] = v;
        proof {
            assert forall|j2: int| 0 <= j2 < j implies #[trigger] pend_or_ok(*c, pat, *sm, x0 + j2, sl@[j2]) by {
                assert(sl@[j2] == s0[j2]);
            }
        }
        proof { assert(pend_or_ok(*c, pat, *sm, x as int, v)); }
        j = j + 1;
    }
    let mut j: usize = 0;
    while j < n
        invariant
            cols_wf(*c), slots_ok(*c, *sm, nb), nr == c.nr, nr >= 1, n == x1 - x0, j <= n,
            lo <= x0 <= x1 <= hi <= c.no, n <= sl@.len(), sl@.len() == old(sl)@.len(),
            bits_ok(*c, pat, bits@, lo as int, hi as int),
            forall|j2: int| 0 <= j2 < j ==> #[trigger] slot_val_ok(*c, pat, *sm, x0 + j2, sl@[j2]),
            forall|j2: int| j <= j2 < n ==> #[trigger] pend_or_ok(*c, pat, *sm, x0 + j2, sl@[j2]),
        decreases n - j,
    {
        proof { assert(pend_or_ok(*c, pat, *sm, x0 + j, sl@[j as int])); }
        let ghost s0 = sl@;
        if sl[j] == PENDING {
            let x = x0 + j;
            let v = slot_exec(sm, nr, c.ock[x]);
            sl[j] = v;
            proof { assert(slot_val_ok(*c, pat, *sm, x as int, v)); }
        }
        proof {
            assert forall|j2: int| 0 <= j2 < j + 1 implies #[trigger] slot_val_ok(*c, pat, *sm, x0 + j2, sl@[j2]) by {
                if j2 < j { assert(sl@[j2] == s0[j2]); }
            }
            assert forall|j2: int| j + 1 <= j2 < n implies #[trigger] pend_or_ok(*c, pat, *sm, x0 + j2, sl@[j2]) by {
                assert(sl@[j2] == s0[j2]);
            }
        }
        j = j + 1;
    }
}

/// Hashed slots: the scatter, the slots of each block of rows looked up first (`block_slots`).
#[verifier::rlimit(40)]
#[inline(never)]
fn scatter_blocks(c: &Cols, sm: &Slots, nb: usize, buf: &mut Vec<u16>, st: &Vec<usize>, pos: &mut Vec<usize>,
    bits: &Vec<u64>, sl: &mut Vec<u64>, lo: usize, hi: usize, Ghost(pat): Ghost<Seq<u8>>) -> (ok: bool)
    requires
        cols_wf(*c), slots_ok(*c, *sm, nb), old(sl)@.len() == SBLOCK,
        lo <= hi <= c.no, bits_ok(*c, pat, bits@, lo as int, hi as int),
        bucket_ok(*c, pat, *sm, nb as int, old(buf)@, st@, old(pos)@, lo as int, lo as int),
    ensures
        final(buf)@.len() == old(buf)@.len(), final(sl)@.len() == SBLOCK,
        ok ==> bucket_ok(*c, pat, *sm, nb as int, final(buf)@, st@, final(pos)@, lo as int, hi as int),
    no_unwind
{
    let nr = c.nr;
    if nr == 0 {
        proof {
            assert forall|i: int| 0 <= i < c.nr implies #[trigger] occ_of(region(buf@, st@, pos@, bucket(i)), boff(i))
                == crange(*c, pat, *sm, i, lo as int, hi as int) by {}
        }
        return true;
    }
    let mut x = lo;
    let mut x0 = lo;
    let mut x1 = lo;
    while x < hi
        invariant
            cols_wf(*c), slots_ok(*c, *sm, nb), nr == c.nr, nr >= 1,
            lo <= x0 <= x <= x1 <= hi <= c.no, x1 - x0 <= sl@.len(), sl@.len() == SBLOCK,
            bits_ok(*c, pat, bits@, lo as int, hi as int),
            forall|j: int| 0 <= j < x1 - x0 ==> #[trigger] slot_val_ok(*c, pat, *sm, x0 + j, sl@[j]),
            buf@.len() == old(buf)@.len(),
            bucket_ok(*c, pat, *sm, nb as int, buf@, st@, pos@, lo as int, x as int),
        decreases hi - x,
    {
        if x == x1 {
            x0 = x;
            x1 = if hi - x > SBLOCK { x + SBLOCK } else { hi };
            block_slots(c, sm, nb, bits, lo, hi, x0, x1, sl, Ghost(pat));
        }
        let ghost (buf0, pos0) = (buf@, pos@);
        let ghost kx = kidx(*c, pat, *sm, x as int);
        let k = sl[x - x0];
        proof { assert(slot_val_ok(*c, pat, *sm, x0 + (x - x0), sl@[x - x0])); }
        if k < nr as u64 {
            proof { lemma_split_bits(k); }
            let b = (k >> 16u64) as usize;
            proof { lemma_region(buf@, st@, pos@, nb as int, b as int); }
            let p = pos[b];
            if p >= st[b + 1] {
                return false;
            }
            buf[p] = (k & 0xffffu64) as u16;
            pos[b] = p + 1;
            proof {
                assert(kx == k as int);
                lemma_scatter_row(*c, pat, *sm, nb as int, buf0, st@, pos0, buf@, pos@, lo as int, x as int);
            }
        } else {
            proof {
                assert(kx == -1);
                lemma_scatter_row(*c, pat, *sm, nb as int, buf0, st@, pos0, buf@, pos@, lo as int, x as int);
            }
        }
        x = x + 1;
    }
    true
}

// ------------------------------------------------------------------------------------------------ radix lookups

/// The keys of the counted rows `y` of `x0..x` (bit `y - lo` clear) whose table is `p`, in row order.
pub open spec fn kseq(c: Cols, bits: Seq<u64>, lo: int, x0: int, x: int, pmask: u64, p: int) -> Seq<i64>
    decreases x - x0,
{
    if x <= x0 {
        Seq::empty()
    } else {
        let s = kseq(c, bits, lo, x0, x - 1, pmask, p);
        if !bit_of(bits, x - 1 - lo) && kpart(pmask, c.ock@[x - 1]) == p { s.push(c.ock@[x - 1]) } else { s }
    }
}

/// The number of keys of `s` whose slot is `i`.
pub open spec fn kcount(sm: Slots, s: Seq<i64>, i: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { kcount(sm, s.drop_last(), i) + if slot_of(sm, s.last()) == i { 1nat } else { 0nat } }
}

proof fn lemma_kcount_push(sm: Slots, s: Seq<i64>, k: i64, i: int)
    ensures kcount(sm, s.push(k), i) == kcount(sm, s, i) + if slot_of(sm, k) == i { 1nat } else { 0nat },
{
    assert(s.push(k).drop_last() =~= s);
}

proof fn lemma_kcount_add(sm: Slots, a: Seq<i64>, b: Seq<i64>, i: int)
    ensures kcount(sm, a + b, i) == kcount(sm, a, i) + kcount(sm, b, i),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_kcount_add(sm, a, b.drop_last(), i);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// No key of `s` has slot `i`.
proof fn lemma_kcount_none(sm: Slots, s: Seq<i64>, i: int)
    requires forall|q: int| 0 <= q < s.len() ==> slot_of(sm, #[trigger] s[q]) != i,
    ensures kcount(sm, s, i) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|q: int| 0 <= q < t.len() implies slot_of(sm, #[trigger] t[q]) != i by { assert(t[q] == s[q]); }
        lemma_kcount_none(sm, t, i);
        assert(slot_of(sm, s[s.len() - 1]) != i);
    }
}

/// `kseq` grows by one entry per row of its table, and holds keys of table `p` only.
proof fn lemma_kseq(c: Cols, bits: Seq<u64>, lo: int, x0: int, x: int, y: int, pmask: u64, p: int)
    requires x0 <= x <= y,
    ensures
        kseq(c, bits, lo, x0, x, pmask, p).len() <= kseq(c, bits, lo, x0, y, pmask, p).len(),
        kseq(c, bits, lo, x0, x, pmask, p).len() <= x - x0,
        forall|q: int| 0 <= q < kseq(c, bits, lo, x0, x, pmask, p).len() ==>
            kpart(pmask, #[trigger] kseq(c, bits, lo, x0, x, pmask, p)[q]) == p,
    decreases y - x0,
{
    if x < y {
        lemma_kseq(c, bits, lo, x0, x, y - 1, pmask, p);
    } else if x > x0 {
        lemma_kseq(c, bits, lo, x0, x - 1, x - 1, pmask, p);
        let s = kseq(c, bits, lo, x0, x - 1, pmask, p);
        let t = kseq(c, bits, lo, x0, x, pmask, p);
        assert forall|q: int| 0 <= q < t.len() implies kpart(pmask, #[trigger] t[q]) == p by {
            if q < s.len() { assert(t[q] == s[q]); }
        }
    }
}

/// The keys of table `kpart(cck[i])` count slot `i` as often as the rows `x0..x` do.
proof fn lemma_kseq_crange(c: Cols, pat: Seq<u8>, sm: Slots, pmask: u64, bits: Seq<u64>, lo: int, hi: int, x0: int,
    x: int, i: int)
    requires
        sm is Hash && sm->Hash_pmask == pmask && hash_keys_ok(sm, c.cck@),
        bits_ok(c, pat, bits, lo, hi), lo <= x0 <= x <= hi, 0 <= i < c.nr, c.nr <= c.cck@.len(),
    ensures kcount(sm, kseq(c, bits, lo, x0, x, pmask, kpart(pmask, c.cck@[i])), i) == crange(c, pat, sm, i, x0, x),
    decreases x - x0,
{
    let pp = kpart(pmask, c.cck@[i]);
    if x > x0 {
        lemma_kseq_crange(c, pat, sm, pmask, bits, lo, hi, x0, x - 1, i);
        let y = x - 1;
        let s = kseq(c, bits, lo, x0, y, pmask, pp);
        let k = c.ock@[y];
        assert(bit_of(bits, y - lo) == !counted_row(c, pat, y));
        if !bit_of(bits, y - lo) && kpart(pmask, k) == pp {
            lemma_kcount_push(sm, s, k, i);
        } else if slot_of(sm, k) == i {
            assert(c.cck@[slot_of(sm, k)] == k);
        }
    }
}

/// The first `p` sections of the keys sorted by table count slot `i` as often as section `kpart(cck[i])` when it is
/// one of them, else never.
#[verifier::rlimit(40)]
proof fn lemma_sections_prefix(c: Cols, sm: Slots, pmask: u64, bits: Seq<u64>, lo: int, x0: int, x1: int,
    off: Seq<usize>, ks: Seq<i64>, i: int, p: int)
    requires
        sm is Hash && hash_keys_ok(sm, c.cck@), 0 <= i < c.cck@.len(), x0 <= x1, 0 <= p <= pmask + 1,
        sections_ok(off, pmask + 1, ks.len() as int),
        forall|p2: int| 0 <= p2 <= pmask ==>
            #[trigger] ks.subrange(off[p2] as int, off[p2 + 1] as int) == kseq(c, bits, lo, x0, x1, pmask, p2),
    ensures ({
        let pp = kpart(pmask, c.cck@[i]);
        kcount(sm, ks.subrange(0, off[p] as int), i) == if pp < p { kcount(sm, kseq(c, bits, lo, x0, x1, pmask, pp), i) } else { 0 }
    }),
    decreases p,
{
    let pp = kpart(pmask, c.cck@[i]);
    let np = pmask + 1;
    if p == 0 {
        assert(ks.subrange(0, off[0] as int) =~= Seq::<i64>::empty());
    } else {
        let p1 = p - 1;
        lemma_sections_prefix(c, sm, pmask, bits, lo, x0, x1, off, ks, i, p1);
        assert(p1 + 1 == p);
        let sec = ks.subrange(off[p1] as int, off[p1 + 1] as int);
        assert(sec == kseq(c, bits, lo, x0, x1, pmask, p1));
        assert(off[p1] <= off[p] <= off[np]);
        assert(ks.subrange(0, off[p] as int) =~= ks.subrange(0, off[p1] as int) + sec);
        lemma_kcount_add(sm, ks.subrange(0, off[p1] as int), sec, i);
        if p1 != pp {
            lemma_kseq(c, bits, lo, x0, x1, x1, pmask, p1);
            lemma_sec_none(c, sm, pmask, sec, i, p1);
        }
    }
}

/// Keys of table `p` never have the slot of a customer whose key lies in another table.
proof fn lemma_sec_none(c: Cols, sm: Slots, pmask: u64, sec: Seq<i64>, i: int, p: int)
    requires
        sm is Hash && hash_keys_ok(sm, c.cck@), 0 <= i < c.cck@.len(), p != kpart(pmask, c.cck@[i]),
        forall|q: int| 0 <= q < sec.len() ==> kpart(pmask, #[trigger] sec[q]) == p,
    ensures kcount(sm, sec, i) == 0,
{
    assert forall|q: int| 0 <= q < sec.len() implies slot_of(sm, #[trigger] sec[q]) != i by {
        if slot_of(sm, sec[q]) == i {
            assert(c.cck@[slot_of(sm, sec[q])] == sec[q]);
        }
    }
    lemma_kcount_none(sm, sec, i);
}

/// The keys sorted by table count slot `i` as often as the rows `x0..x1` do.
proof fn lemma_sections_crange(c: Cols, pat: Seq<u8>, sm: Slots, pmask: u64, bits: Seq<u64>, lo: int, hi: int, x0: int,
    x1: int, off: Seq<usize>, ks: Seq<i64>, i: int)
    requires
        sm is Hash && sm->Hash_pmask == pmask && hash_keys_ok(sm, c.cck@),
        bits_ok(c, pat, bits, lo, hi), lo <= x0 <= x1 <= hi, 0 <= i < c.nr, c.nr <= c.cck@.len(),
        sections_ok(off, pmask + 1, ks.len() as int),
        forall|p: int| 0 <= p <= pmask ==>
            #[trigger] ks.subrange(off[p] as int, off[p + 1] as int) == kseq(c, bits, lo, x0, x1, pmask, p),
    ensures kcount(sm, ks, i) == crange(c, pat, sm, i, x0, x1),
{
    lemma_and_le(mix(c.cck@[i]) >> 32u64, pmask);
    lemma_sections_prefix(c, sm, pmask, bits, lo, x0, x1, off, ks, i, pmask + 1);
    assert(ks.subrange(0, off[pmask + 1] as int) =~= ks);
    lemma_kseq_crange(c, pat, sm, pmask, bits, lo, hi, x0, x1, i);
}

/// `crange` over two adjacent ranges.
proof fn lemma_crange_add(c: Cols, pat: Seq<u8>, sm: Slots, i: int, lo: int, x0: int, x1: int)
    requires lo <= x0 <= x1,
    ensures crange(c, pat, sm, i, lo, x1) == crange(c, pat, sm, i, lo, x0) + crange(c, pat, sm, i, x0, x1),
    decreases x1 - x0,
{
    if x1 > x0 {
        lemma_crange_add(c, pat, sm, i, lo, x0, x1 - 1);
    }
}

/// The keys of the counted rows of `x0..x1` sorted by table (a counting sort): section `p` of `ks` is `kseq(.., p)`.
#[verifier::rlimit(80)]
fn part_keys(c: &Cols, bits: &Vec<u64>, lo: usize, x0: usize, x1: usize, pmask: u64) -> (r: Option<(Vec<usize>, Vec<i64>)>)
    requires cols_wf(*c), lo <= x0 <= x1 <= c.no, x1 - lo <= 64 * bits@.len(), pmask < 0x10_0000,
    ensures
        r matches Some((off, ks)) ==> sections_ok(off@, pmask + 1, ks@.len() as int)
            && forall|p: int| 0 <= p <= pmask ==> #[trigger] ks@.subrange(off@[p] as int, off@[p + 1] as int)
                == kseq(*c, bits@, lo as int, x0 as int, x1 as int, pmask, p),
{
    let np = pmask as usize + 1;
    let ghost nw = bits@.len();
    let ghost bs = bits@;
    // the size of each section
    let mut cnt = zeros_usize(np + 1);
    let mut x = x0;
    while x < x1
        invariant
            x0 <= x <= x1, lo <= x0, x1 <= c.no, cols_wf(*c), bits@ == bs, bits@.len() == nw,
            x1 - lo <= 64 * nw,
            np == pmask + 1, pmask < 0x10_0000, cnt@.len() == np + 1,
            forall|p: int| 0 <= p < np ==> #[trigger] cnt@[p + 1] as int == kseq(*c, bs, lo as int, x0 as int, x as int, pmask, p).len(),
        decreases x1 - x,
    {
        let i = x - lo;
        proof { lemma_word(i as int, nw as int); }
        let m = (bits[i / 64] >> ((i % 64) as u64)) & 1u64;
        proof { lemma_bit_01(bs[(i / 64) as int], (i % 64) as u64); }
        if m == 0u64 {
            let h = mix_exec(c.ock[x]);
            proof { lemma_and_le(h >> 32u64, pmask); }
            let p = ((h >> 32u64) & pmask) as usize;
            proof { lemma_kseq(*c, bs, lo as int, x0 as int, x as int, x as int, pmask, p as int); }
            let ghost c0 = cnt@;
            cnt[p + 1] = cnt[p + 1] + 1;
            proof {
                assert forall|p2: int| 0 <= p2 < np implies #[trigger] cnt@[p2 + 1] as int
                    == kseq(*c, bs, lo as int, x0 as int, x + 1, pmask, p2).len() by {
                    if p2 != p { assert(cnt@[p2 + 1] == c0[p2 + 1]); }
                }
            }
        }
        x = x + 1;
    }
    let (off, fill) = match sections_of(&cnt, np) {
        Some(r) => r,
        None => { return None; },
    };
    let total = off[np];
    proof {
        assert forall|p: int| 0 <= p < np implies #[trigger] off@[p + 1] - off@[p]
            == kseq(*c, bs, lo as int, x0 as int, x1 as int, pmask, p).len() by {
            assert(off@[p + 1] - off@[p] == cnt@[p + 1]);
        }
        assert forall|p: int| 0 <= p < np implies off@[p] <= #[trigger] fill@[p] <= off@[p + 1] by {
            assert(fill@[p] == off@[p]);
            assert(off@[p] <= off@[p + 1]);
        }
    }
    let mut fill = fill;
    let mut ks = zeros_i64(total);
    let mut x = x0;
    proof {
        assert forall|p: int| 0 <= p < np implies
            #[trigger] ks@.subrange(off@[p] as int, fill@[p] as int) == kseq(*c, bs, lo as int, x0 as int, x0 as int, pmask, p) by {
            assert(ks@.subrange(off@[p] as int, fill@[p] as int) =~= Seq::<i64>::empty());
        }
    }
    while x < x1
        invariant
            x0 <= x <= x1, lo <= x0, x1 <= c.no, cols_wf(*c), bits@ == bs, bits@.len() == nw, x1 - lo <= 64 * nw,
            np == pmask + 1, pmask < 0x10_0000,
            fill@.len() == np, ks@.len() == total, sections_ok(off@, np as int, total as int),
            forall|p: int| 0 <= p < np ==>
                #[trigger] off@[p + 1] - off@[p] == kseq(*c, bs, lo as int, x0 as int, x1 as int, pmask, p).len(),
            forall|p: int| 0 <= p < np ==> off@[p] <= #[trigger] fill@[p] <= off@[p + 1],
            forall|p: int| 0 <= p < np ==>
                #[trigger] ks@.subrange(off@[p] as int, fill@[p] as int) == kseq(*c, bs, lo as int, x0 as int, x as int, pmask, p),
        decreases x1 - x,
    {
        let i = x - lo;
        proof { lemma_word(i as int, nw as int); }
        let m = (bits[i / 64] >> ((i % 64) as u64)) & 1u64;
        proof { lemma_bit_01(bs[(i / 64) as int], (i % 64) as u64); }
        if m == 0u64 {
            let k = c.ock[x];
            let h = mix_exec(k);
            proof { lemma_and_le(h >> 32u64, pmask); }
            let p = ((h >> 32u64) & pmask) as usize;
            proof {
                lemma_kseq(*c, bs, lo as int, x0 as int, x + 1, x1 as int, pmask, p as int);
                assert(kseq(*c, bs, lo as int, x0 as int, x + 1, pmask, p as int)
                    == kseq(*c, bs, lo as int, x0 as int, x as int, pmask, p as int).push(k));
                assert(ks@.subrange(off@[p as int] as int, fill@[p as int] as int).len() == fill@[p as int] - off@[p as int]);
            }
            let f = fill[p];
            let ghost (k0, f0) = (ks@, fill@);
            ks[f] = k;
            fill[p] = f + 1;
            proof {
                lemma_fill_step(off@, np as int, total as int, f0, fill@, k0, ks@, p as int, k);
                assert forall|p2: int| 0 <= p2 < np implies #[trigger] ks@.subrange(off@[p2] as int, fill@[p2] as int)
                    == kseq(*c, bs, lo as int, x0 as int, x + 1, pmask, p2) by {
                    if p2 != p {
                        assert(ks@.subrange(off@[p2] as int, fill@[p2] as int) == k0.subrange(off@[p2] as int, f0[p2] as int));
                    }
                }
            }
        } else {
            proof {
                assert forall|p2: int| 0 <= p2 < np implies #[trigger] kseq(*c, bs, lo as int, x0 as int, x + 1, pmask, p2)
                    == kseq(*c, bs, lo as int, x0 as int, x as int, pmask, p2) by {}
            }
        }
        x = x + 1;
    }
    proof {
        assert forall|p: int| 0 <= p <= pmask implies #[trigger] ks@.subrange(off@[p] as int, off@[p + 1] as int)
            == kseq(*c, bs, lo as int, x0 as int, x1 as int, pmask, p) by {
            assert(ks@.subrange(off@[p] as int, fill@[p] as int).len() == fill@[p] - off@[p]);
            assert(fill@[p] == off@[p + 1]);
        }
    }
    Some((off, ks))
}

/// A task's buckets hold its counting rows `[lo, x0)` and the keys `pre`.
pub open spec fn bucket_keys(c: Cols, pat: Seq<u8>, sm: Slots, nb: int, buf: Seq<u16>, st: Seq<usize>, pos: Seq<usize>,
    lo: int, x0: int, pre: Seq<i64>) -> bool
{
    &&& layout_ok(buf.len() as int, st, pos, nb)
    &&& forall|b: int, s: int| #![trigger buf[s], pos[b]] 0 <= b < nb && st[b] <= s < pos[b] ==>
            b * (SPAN as int) + (buf[s] as int) < c.nr
    &&& forall|i: int| 0 <= i < c.nr ==> #[trigger] occ_of(region(buf, st, pos, bucket(i)), boff(i))
            == crange(c, pat, sm, i, lo, x0) + kcount(sm, pre, i)
}

/// Hashed slots, one task holding at least as many rows as there are customers: per chunk of rows, the counted
/// rows' keys sorted by table (`part_keys`), then looked up table by table, so that each small table
/// (`keys::build_slots` with `small`) stays in the caches while its keys are looked up; the slots are scattered as
/// they are found.
#[verifier::rlimit(40)]
fn scatter_radix(c: &Cols, sm: &Slots, tv: &Vec<KeyTab>, pmask: u64, nb: usize, buf: &mut Vec<u16>, st: &Vec<usize>,
    pos: &mut Vec<usize>, bits: &Vec<u64>, lo: usize, hi: usize, Ghost(pat): Ghost<Seq<u8>>) -> (ok: bool)
    requires
        cols_wf(*c), slots_ok(*c, *sm, nb), sm is Hash && sm->Hash_pmask == pmask && sm->Hash_tabs@ == tv@,
        hash_keys_ok(*sm, c.cck@), c.nr <= c.nc,
        lo <= hi <= c.no, bits_ok(*c, pat, bits@, lo as int, hi as int),
        bucket_ok(*c, pat, *sm, nb as int, old(buf)@, st@, old(pos)@, lo as int, lo as int),
    ensures
        final(buf)@.len() == old(buf)@.len(),
        ok ==> bucket_ok(*c, pat, *sm, nb as int, final(buf)@, st@, final(pos)@, lo as int, hi as int),
{
    if pmask >= 0x10_0000 {
        return false;
    }
    let nr = c.nr;
    let ghost blen = buf@.len();
    // chunks of 16 times the customers (8 bytes of keys per row): each table meets many lookups per entry line
    let ch = if c.nc < 0x0400_0000 { 16 * c.nc + 65536 } else { 0x4000_0000 };
    let mut x0 = lo;
    while x0 < hi
        invariant
            cols_wf(*c), slots_ok(*c, *sm, nb), sm is Hash && sm->Hash_pmask == pmask && sm->Hash_tabs@ == tv@,
            hash_keys_ok(*sm, c.cck@), c.nr <= c.nc, nr == c.nr, pmask < 0x10_0000, ch >= 1,
            lo <= x0 <= hi <= c.no, bits_ok(*c, pat, bits@, lo as int, hi as int), buf@.len() == blen,
            blen == old(buf)@.len(),
            bucket_ok(*c, pat, *sm, nb as int, buf@, st@, pos@, lo as int, x0 as int),
        decreases hi - x0,
    {
        let x1 = if hi - x0 > ch { x0 + ch } else { hi };
        let (off, ks) = match part_keys(c, bits, lo, x0, x1, pmask) {
            Some(r) => r,
            None => { return false; },
        };
        let nk = ks.len();
        let mut q: usize = 0;
        proof {
            assert(ks@.subrange(0, 0) =~= Seq::<i64>::empty());
            assert forall|i: int| 0 <= i < c.nr implies #[trigger] occ_of(region(buf@, st@, pos@, bucket(i)), boff(i))
                == crange(*c, pat, *sm, i, lo as int, x0 as int) + kcount(*sm, ks@.subrange(0, 0), i) by {}
        }
        while q < nk
            invariant
                cols_wf(*c), slots_ok(*c, *sm, nb), sm is Hash && sm->Hash_pmask == pmask && sm->Hash_tabs@ == tv@,
                hash_keys_ok(*sm, c.cck@), nr == c.nr, pmask < 0x10_0000, nk == ks@.len(), q <= nk, buf@.len() == blen,
                blen == old(buf)@.len(),
                bucket_keys(*c, pat, *sm, nb as int, buf@, st@, pos@, lo as int, x0 as int, ks@.subrange(0, q as int)),
            decreases nk - q,
        {
            let k = ks[q];
            let h = mix_exec(k);
            proof { lemma_and_le(h >> 32u64, pmask); }
            let p = ((h >> 32u64) & pmask) as usize;
            proof {
                assert(tv@.len() == pmask + 1);
                assert(slot_of(*sm, k) == tfind(tv@[p as int].ents@, tv@[p as int].mask, tv@[p as int].seed, k));
                assert(tab_wf(tv@[p as int]));
                assert(p as int == kpart(pmask, k));
            }
            let v = find_exec(&tv[p], k, h) as u64;
            let ghost (buf0, pos0) = (buf@, pos@);
            proof {
                assert(ks@.subrange(0, q + 1) =~= ks@.subrange(0, q as int).push(k));
                lemma_kcount_push(*sm, ks@.subrange(0, q as int), k, 0);
            }
            if v < nr as u64 {
                proof {
                    lemma_split_bits(v);
                    assert(slot_of(*sm, k) == v as int);
                }
                let b = (v >> 16u64) as usize;
                proof { lemma_region(buf@, st@, pos@, nb as int, b as int); }
                let pp = pos[b];
                if pp >= st[b + 1] {
                    return false;
                }
                buf[pp] = (v & 0xffffu64) as u16;
                pos[b] = pp + 1;
                proof {
                    lemma_push_slot(*c, nb as int, buf0, st@, pos0, buf@, pos@, v as int);
                    assert forall|i: int| 0 <= i < c.nr implies #[trigger] occ_of(region(buf@, st@, pos@, bucket(i)), boff(i))
                        == crange(*c, pat, *sm, i, lo as int, x0 as int) + kcount(*sm, ks@.subrange(0, q + 1), i) by {
                        lemma_kcount_push(*sm, ks@.subrange(0, q as int), k, i);
                    }
                }
            } else {
                proof {
                    assert(!(0 <= slot_of(*sm, k) < c.nr));
                    assert forall|i: int| 0 <= i < c.nr implies #[trigger] occ_of(region(buf@, st@, pos@, bucket(i)), boff(i))
                        == crange(*c, pat, *sm, i, lo as int, x0 as int) + kcount(*sm, ks@.subrange(0, q + 1), i) by {
                        lemma_kcount_push(*sm, ks@.subrange(0, q as int), k, i);
                    }
                }
            }
            q = q + 1;
        }
        proof {
            assert(ks@.subrange(0, nk as int) =~= ks@);
            assert forall|i: int| 0 <= i < c.nr implies #[trigger] occ_of(region(buf@, st@, pos@, bucket(i)), boff(i))
                == crange(*c, pat, *sm, i, lo as int, x1 as int) by {
                lemma_sections_crange(*c, pat, *sm, pmask, bits@, lo as int, hi as int, x0 as int, x1 as int, off@, ks@, i);
                lemma_crange_add(*c, pat, *sm, i, lo as int, x0 as int, x1 as int);
            }
        }
        x0 = x1;
    }
    true
}

/// Hashed slots: the bucket sizes, the slots of each block of rows looked up first.
#[inline(never)]
fn sizes_blocks(c: &Cols, sm: &Slots, nb: usize, bits: &Vec<u64>, sl: &mut Vec<u64>, lo: usize, hi: usize,
    Ghost(pat): Ghost<Seq<u8>>) -> (cnt: Vec<usize>)
    requires
        cols_wf(*c), slots_ok(*c, *sm, nb), lo <= hi <= c.no, bits_ok(*c, pat, bits@, lo as int, hi as int),
        old(sl)@.len() == SBLOCK,
    ensures cnt@.len() == nb, final(sl)@.len() == SBLOCK,
{
    let mut cnt = zeros_usize(nb);
    let nr = c.nr;
    if nr == 0 {
        return cnt;
    }
    let mut x = lo;
    let mut x0 = lo;
    let mut x1 = lo;
    while x < hi
        invariant
            cols_wf(*c), slots_ok(*c, *sm, nb), nr == c.nr, nr >= 1,
            lo <= x0 <= x <= x1 <= hi <= c.no, x1 - x0 <= sl@.len(), sl@.len() == SBLOCK,
            bits_ok(*c, pat, bits@, lo as int, hi as int), cnt@.len() == nb,
            forall|b: int| 0 <= b < nb ==> #[trigger] cnt@[b] <= x - lo,
        decreases hi - x,
    {
        if x == x1 {
            x0 = x;
            x1 = if hi - x > SBLOCK { x + SBLOCK } else { hi };
            block_slots(c, sm, nb, bits, lo, hi, x0, x1, sl, Ghost(pat));
        }
        let k = sl[x - x0];
        if k < nr as u64 {
            proof { lemma_split_bits(k); }
            let b = (k >> 16u64) as usize;
            cnt[b] = cnt[b] + 1;
        }
        x = x + 1;
    }
    cnt
}

/// Dense slots: the scatter in one tight pass over `o_custkey`.
#[inline(never)]
fn scatter_dense(c: &Cols, sm: &Slots, base: i64, nb: usize, buf: &mut Vec<u16>, st: &Vec<usize>, pos: &mut Vec<usize>,
    bits: &Vec<u64>, lo: usize, hi: usize, Ghost(pat): Ghost<Seq<u8>>) -> (ok: bool)
    requires
        cols_wf(*c), slots_ok(*c, *sm, nb), *sm == (Slots::Dense { base }),
        lo <= hi <= c.no, bits_ok(*c, pat, bits@, lo as int, hi as int),
        bucket_ok(*c, pat, *sm, nb as int, old(buf)@, st@, old(pos)@, lo as int, lo as int),
    ensures
        final(buf)@.len() == old(buf)@.len(),
        ok ==> bucket_ok(*c, pat, *sm, nb as int, final(buf)@, st@, final(pos)@, lo as int, hi as int),
    no_unwind
{
    let nr = c.nr;
    if nr == 0 {
        proof {
            assert forall|i: int| 0 <= i < c.nr implies #[trigger] occ_of(region(buf@, st@, pos@, bucket(i)), boff(i))
                == crange(*c, pat, *sm, i, lo as int, hi as int) by {}
        }
        return true;
    }
    // the largest slot's key `base + nr - 1` (it fits: `base + nr <= i64::MAX + 1`)
    let hi_key: i64 = base + (nr - 1) as i64;
    let ghost nw = bits@.len();
    let mut x = lo;
    while x < hi
        invariant
            cols_wf(*c), slots_ok(*c, *sm, nb), *sm == (Slots::Dense { base }), nr == c.nr, nr >= 1, hi_key as int == base as int + nr as int - 1,
            lo <= x <= hi <= c.no, bits@.len() == nw, bits_ok(*c, pat, bits@, lo as int, hi as int),
            buf@.len() == old(buf)@.len(),
            bucket_ok(*c, pat, *sm, nb as int, buf@, st@, pos@, lo as int, x as int),
        decreases hi - x,
    {
        let ghost (buf0, pos0) = (buf@, pos@);
        let ghost kx = kidx(*c, pat, *sm, x as int);
        let i = x - lo;
        proof { lemma_word(i as int, nw as int); }
        let m = (bits[i / 64] >> ((i % 64) as u64)) & 1u64;
        proof {
            lemma_bit_01(bits@[(i / 64) as int], (i % 64) as u64);
            assert(bit_of(bits@, x - lo) == !counted_row(*c, pat, x as int));
        }
        if m == 0u64 {
            let o = c.ock[x];
            if base <= o && o <= hi_key {
                let k = (o - base) as u64;
                proof { lemma_split_bits(k); }
                let b = (k >> 16u64) as usize;
                proof { lemma_region(buf@, st@, pos@, nb as int, b as int); }
                let p = pos[b];
                if p >= st[b + 1] {
                    return false;
                }
                buf[p] = (k & 0xffffu64) as u16;
                pos[b] = p + 1;
                proof {
                    assert(kx == k as int);
                    lemma_scatter_row(*c, pat, *sm, nb as int, buf0, st@, pos0, buf@, pos@, lo as int, x as int);
                }
            } else {
                proof {
                    assert(kx == -1);
                    lemma_scatter_row(*c, pat, *sm, nb as int, buf0, st@, pos0, buf@, pos@, lo as int, x as int);
                }
            }
        } else {
            proof {
                assert(kx == -1);
                lemma_scatter_row(*c, pat, *sm, nb as int, buf0, st@, pos0, buf@, pos@, lo as int, x as int);
            }
        }
        x = x + 1;
    }
    true
}

/// Dense slots: the bucket sizes in one pass.
fn sizes_dense(c: &Cols, sm: &Slots, base: i64, nb: usize, bits: &Vec<u64>, lo: usize, hi: usize, Ghost(pat): Ghost<Seq<u8>>)
    -> (cnt: Vec<usize>)
    requires cols_wf(*c), slots_ok(*c, *sm, nb), *sm == (Slots::Dense { base }), lo <= hi <= c.no, bits_ok(*c, pat, bits@, lo as int, hi as int),
    ensures cnt@.len() == nb,
{
    let mut cnt = zeros_usize(nb);
    let nr = c.nr;
    if nr == 0 {
        return cnt;
    }
    let hi_key: i64 = base + (nr - 1) as i64;
    let ghost nw = bits@.len();
    let mut x = lo;
    while x < hi
        invariant
            cols_wf(*c), slots_ok(*c, *sm, nb), *sm == (Slots::Dense { base }), nr == c.nr, nr >= 1, hi_key as int == base as int + nr as int - 1,
            lo <= x <= hi <= c.no, bits@.len() == nw, bits_ok(*c, pat, bits@, lo as int, hi as int), cnt@.len() == nb,
            forall|b: int| 0 <= b < nb ==> #[trigger] cnt@[b] <= x - lo,
        decreases hi - x,
    {
        let i = x - lo;
        proof { lemma_word(i as int, nw as int); }
        let m = (bits[i / 64] >> ((i % 64) as u64)) & 1u64;
        if m == 0u64 {
            let o = c.ock[x];
            if base <= o && o <= hi_key {
                let k = (o - base) as u64;
                proof { lemma_split_bits(k); }
                let b = (k >> 16u64) as usize;
                cnt[b] = cnt[b] + 1;
            }
        }
        x = x + 1;
    }
    cnt
}

/// The scatter of rows `lo..hi` (the bitmap marks the rows that are not counted), from empty buckets: `false` when a
/// bucket's room is full. Dense slots: one tight pass; hashed slots: blocks of lookups first (`block_slots`), or,
/// when the range holds at least as many rows as there are customers and the keys lie in several tables, lookups
/// table by table (`scatter_radix`).
fn scatter_range(c: &Cols, sm: &Slots, nb: usize, buf: &mut Vec<u16>, st: &Vec<usize>, pos: &mut Vec<usize>,
    bits: &Vec<u64>, sl: &mut Vec<u64>, lo: usize, hi: usize, Ghost(pat): Ghost<Seq<u8>>) -> (ok: bool)
    requires
        cols_wf(*c), slots_ok(*c, *sm, nb), old(sl)@.len() == SBLOCK,
        sm is Hash ==> hash_keys_ok(*sm, c.cck@) && c.nr <= c.nc,
        lo <= hi <= c.no, bits_ok(*c, pat, bits@, lo as int, hi as int),
        bucket_ok(*c, pat, *sm, nb as int, old(buf)@, st@, old(pos)@, lo as int, lo as int),
    ensures
        final(buf)@.len() == old(buf)@.len(), final(sl)@.len() == SBLOCK,
        ok ==> bucket_ok(*c, pat, *sm, nb as int, final(buf)@, st@, final(pos)@, lo as int, hi as int),
{
    match sm {
        Slots::Dense { base } => scatter_dense(c, sm, *base, nb, buf, st, pos, bits, lo, hi, Ghost(pat)),
        Slots::Hash { tabs, pmask } => if hi - lo >= c.nc && *pmask > 0 {
            scatter_radix(c, sm, &*tabs, *pmask, nb, buf, st, pos, bits, lo, hi, Ghost(pat))
        } else {
            scatter_blocks(c, sm, nb, buf, st, pos, bits, sl, lo, hi, Ghost(pat))
        },
    }
}

/// The number of counted rows of `lo..hi` per bucket (the bitmap marks the rows that are not counted): the sizes of an
/// exact layout. Only a size: the scatter checks every room.
fn bucket_sizes(c: &Cols, sm: &Slots, nb: usize, bits: &Vec<u64>, sl: &mut Vec<u64>, lo: usize, hi: usize,
    Ghost(pat): Ghost<Seq<u8>>) -> (cnt: Vec<usize>)
    requires
        cols_wf(*c), slots_ok(*c, *sm, nb), lo <= hi <= c.no, bits_ok(*c, pat, bits@, lo as int, hi as int),
        old(sl)@.len() == SBLOCK,
    ensures cnt@.len() == nb, final(sl)@.len() == SBLOCK,
{
    match sm {
        Slots::Dense { base } => sizes_dense(c, sm, *base, nb, bits, lo, hi, Ghost(pat)),
        Slots::Hash { .. } => sizes_blocks(c, sm, nb, bits, sl, lo, hi, Ghost(pat)),
    }
}

/// Whether a strided sample of 1024 rows of `lo..hi` (dense slots `base ..`) puts more than about twice `cap` rows
/// into one bucket (rows sorted or clustered by key): then even rooms of `cap` would overflow. Only a guess: a wrong
/// one costs one counting pass (exact rooms) or one partial scatter (even rooms that overflow).
fn sample_skew(c: &Cols, base: i64, nb: usize, lo: usize, hi: usize, cap: usize) -> (r: bool)
    requires cols_wf(*c), lo <= hi <= c.no, c.no <= u32::MAX, c.nr <= u32::MAX, 1 <= nb,
{
    let rows = hi - lo;
    let s: usize = 1024;
    if rows < 64 * s {
        return false;
    }
    let step = rows / s;
    let q = cap / step;
    let lim = if q > s { s } else { q * 2 + 8 };
    let nr = c.nr as i128;
    let mut cnt = zeros_usize(nb);
    let mut x = lo;
    let mut j: usize = 0;
    while j < s
        invariant
            j <= s, s == 1024, lo <= x < hi, hi <= c.no, c.no <= u32::MAX, c.nr <= u32::MAX, cols_wf(*c),
            nr == c.nr as i128, cnt@.len() == nb, forall|b: int| 0 <= b < nb ==> #[trigger] cnt@[b] <= j,
        decreases s - j,
    {
        let d = (c.ock[x] as i128) - (base as i128);
        if 0 <= d && d < nr {
            let b = (d / 65536) as usize;
            if b < nb {
                let ghost c0 = cnt@;
                cnt[b] = cnt[b] + 1;
                if cnt[b] > lim {
                    return true;
                }
                proof {
                    assert forall|b2: int| 0 <= b2 < nb implies #[trigger] cnt@[b2] <= j + 1 by {
                        if b2 != b { assert(cnt@[b2] == c0[b2]); }
                    }
                }
            }
        }
        if hi - x <= step {
            return false;
        }
        x = x + step;
        j = j + 1;
    }
    false
}

/// The uniform layout: every bucket gets `cap` slots. `None` when `nb * cap` does not fit.
fn uniform_layout(nb: usize, cap: usize) -> (r: Option<(Vec<usize>, Vec<usize>, usize)>)
    requires 1 <= nb <= SPAN,
    ensures
        r matches Some((st, pos, need)) ==> layout_ok(need as int, st@, pos@, nb as int)
            && forall|b: int| 0 <= b < nb ==> #[trigger] pos@[b] == st@[b],
{
    if cap > 0 && nb > usize::MAX / cap {
        return None;
    }
    let mut st: Vec<usize> = Vec::with_capacity(nb + 1);
    let mut pos: Vec<usize> = Vec::with_capacity(nb);
    let mut b: usize = 0;
    let mut at: usize = 0;
    while b < nb
        invariant
            b <= nb, st@.len() == b, pos@.len() == b, at == b * cap, cap == 0 || nb <= usize::MAX / cap,
            forall|x: int| 0 <= x < b ==> #[trigger] st@[x] == x * cap && pos@[x] == st@[x],
        decreases nb - b,
    {
        st.push(at);
        pos.push(at);
        proof {
            assert(at + cap == (b + 1) * cap) by (nonlinear_arith) requires at == b * cap;
            assert((b + 1) * cap <= nb * cap) by (nonlinear_arith) requires b + 1 <= nb, cap >= 0;
            if cap > 0 {
                assert(nb * cap <= (usize::MAX / cap) * cap) by (nonlinear_arith) requires nb <= usize::MAX / cap, cap > 0;
                assert((usize::MAX / cap) * cap <= usize::MAX) by (nonlinear_arith) requires cap > 0;
            }
        }
        at = at + cap;
        b = b + 1;
    }
    let ghost st0 = st@;
    st.push(at);
    proof {
        assert(st@[nb as int] == nb * cap);
        assert forall|x: int| 0 <= x < nb implies st@[x] == x * cap by { assert(st@[x] == st0[x]); }
        assert forall|x: int| 0 <= x < nb implies st@[x] <= #[trigger] pos@[x] <= st@[x + 1] by {
            assert(st@[x] == x * cap);
            assert(st@[x + 1] == (x + 1) * cap);
            assert(x * cap <= (x + 1) * cap) by (nonlinear_arith) requires cap >= 0, x >= 0;
        }
    }
    Some((st, pos, at))
}

/// The exact layout of bucket sizes `cnt`: bucket `b` gets `cnt[b]` slots. `None` when the total does not fit.
fn exact_layout(cnt: &Vec<usize>, nb: usize) -> (r: Option<(Vec<usize>, Vec<usize>, usize)>)
    requires 1 <= nb <= SPAN, cnt@.len() == nb,
    ensures
        r matches Some((st, pos, need)) ==> layout_ok(need as int, st@, pos@, nb as int)
            && forall|b: int| 0 <= b < nb ==> #[trigger] pos@[b] == st@[b],
{
    let mut st: Vec<usize> = Vec::with_capacity(nb + 1);
    let mut pos: Vec<usize> = Vec::with_capacity(nb);
    let mut b: usize = 0;
    let mut at: usize = 0;
    while b < nb
        invariant
            b <= nb, cnt@.len() == nb, st@.len() == b, pos@.len() == b,
            forall|x: int| 0 <= x < b ==> #[trigger] pos@[x] == st@[x],
            forall|x: int| 0 <= x < b ==> #[trigger] st@[x] <= at,
            forall|x: int| 0 <= x < b - 1 ==> #[trigger] st@[x] <= st@[x + 1],
        decreases nb - b,
    {
        let n = cnt[b];
        if n > usize::MAX - at {
            return None;
        }
        let ghost (st0, pos0) = (st@, pos@);
        st.push(at);
        pos.push(at);
        proof {
            assert forall|x: int| 0 <= x < b + 1 implies #[trigger] pos@[x] == st@[x] by {
                if x < b { assert(st@[x] == st0[x] && pos@[x] == pos0[x]); }
            }
            assert forall|x: int| 0 <= x < b + 1 implies #[trigger] st@[x] <= at + n by {
                if x < b { assert(st@[x] == st0[x]); assert(st0[x] <= at); }
            }
            assert forall|x: int| 0 <= x < b implies #[trigger] st@[x] <= st@[x + 1] by {
                if x < b - 1 { assert(st@[x] == st0[x] && st@[x + 1] == st0[x + 1]); }
                else { assert(st0[x] <= at); assert(st@[x] == st0[x] && st@[x + 1] == at); }
            }
        }
        at = at + n;
        b = b + 1;
    }
    let ghost st0 = st@;
    st.push(at);
    proof {
        assert forall|x: int| 0 <= x < nb implies st@[x] <= #[trigger] pos@[x] <= st@[x + 1] by {
            assert(st@[x] == st0[x]);
            if x < nb - 1 { assert(st0[x] <= st0[x + 1]); assert(st@[x + 1] == st0[x + 1]); }
            else { assert(st@[x + 1] == at); }
        }
    }
    Some((st, pos, at))
}

// ------------------------------------------------------------------------------------------------ the task

/// One task of phase 1: orders rows `lo..hi`.
pub struct ScanTask {
    pub c: Cols,
    pub m: Option<SegM>,
    pub toks: Arc<Vec<ETok>>,
    pub kp: Arc<Kmp>,
    pub lo: usize,
    pub hi: usize,
    pub sm: Slots,
    pub nb: usize,
    pub pat: Ghost<Seq<u8>>,
    pub ss: Ghost<Seq<Seq<u8>>>,
    pub g: Ghost<Seq<u8>>,
}

/// A task's result: its buckets when `ok`.
pub struct ScanOut {
    pub buf: Vec<u16>,
    pub st: Vec<usize>,
    pub pos: Vec<usize>,
    pub ok: bool,
    /// When not `ok`: a row whose `LIKE` raises, or `usize::MAX` (another run-time condition failed).
    pub raised: usize,
}

/// The rows of a task's range: buckets, and no raising `LIKE`.
pub open spec fn scan_post(c: Cols, pat: Seq<u8>, sm: Slots, nb: usize, out: ScanOut, lo: int, hi: int) -> bool {
    &&& out.ok ==> {
        &&& bucket_ok(c, pat, sm, nb as int, out.buf@, out.st@, out.pos@, lo, hi)
        &&& forall|x: int| lo <= x < hi ==> #[trigger] like_ok_row(c, pat, x)
    }
    &&& !out.ok && out.raised < usize::MAX ==> lo <= out.raised < hi && !like_ok_row(c, pat, out.raised as int)
}

/// A stopped task's output.
fn failed() -> (out: ScanOut)
    ensures !out.ok, out.raised == usize::MAX,
{
    ScanOut { buf: Vec::new(), st: Vec::new(), pos: Vec::new(), ok: false, raised: usize::MAX }
}

impl WorkerTask for ScanTask {
    type Output = ScanOut;

    open spec fn pre(&self) -> bool {
        &&& cols_wf(self.c) && slots_ok(self.c, self.sm, self.nb) && self.c.no <= u32::MAX
        &&& self.sm is Hash ==> hash_keys_ok(self.sm, self.c.cck@) && self.c.nr <= self.c.nc
        &&& matcher_ok(self.m, self.pat@, self.ss@, self.g@)
        &&& view_toks(self.toks@) == toks_of(self.pat@)
        &&& kmp_ok(view_toks(self.toks@), *self.kp)
        &&& self.lo <= self.hi <= self.c.no
    }

    open spec fn post(&self, out: ScanOut) -> bool {
        scan_post(self.c, self.pat@, self.sm, self.nb, out, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: ScanOut) {
        let ScanTask { c, m, toks, kp, lo, hi, sm, nb, pat, ss, g } = self;
        let rows = hi - lo;
        let mut flags = zeros_u8(BLOCK);
        // one bit per row of the range
        let mut bits = zeros_u64(rows / 64 + 1);
        proof { lemma_bits_empty(c, pat@, bits@, lo as int); }
        let (mok, b0) = mark_range(&c, &m, &*toks, &*kp, &mut flags, &mut bits, lo, hi, Ghost(pat@), Ghost(ss@), Ghost(g@));
        if !mok {
            // a raising `LIKE` in the block from `b0`: the statement's error, whatever the other rows hold
            let b1 = if hi - b0 > BLOCK { b0 + BLOCK } else { hi };
            let xe = find_raise(&c, &*toks, &*kp, b0, b1, Ghost(pat@));
            return ScanOut { buf: Vec::new(), st: Vec::new(), pos: Vec::new(), ok: false, raised: xe };
        }
        let mut sl = zeros_u64(SBLOCK);
        // first try: even rooms of 1.25 times the even share of the range's rows
        let per = rows / nb;
        if per > (usize::MAX - 64) / 2 {
            return failed();
        }
        let cap = per + per / 4 + 64;
        // a strided sample of the keys that shows a bucket far over its even room goes to exact rooms at once
        let skew = match &sm {
            Slots::Dense { base } => sample_skew(&c, *base, nb, lo, hi, cap),
            Slots::Hash { .. } => false,
        };
        match if skew { None } else { uniform_layout(nb, cap) } {
            Some((st, pos, need)) => {
                let mut buf = zeros_u16(need);
                let mut pos = pos;
                proof { lemma_buckets_empty(c, pat@, sm, nb as int, buf@, st@, pos@, lo as int); }
                if scatter_range(&c, &sm, nb, &mut buf, &st, &mut pos, &bits, &mut sl, lo, hi, Ghost(pat@)) {
                    return ScanOut { buf, st, pos, ok: true, raised: usize::MAX };
                }
            },
            None => {},
        }
        // a room overflowed: exact rooms
        let sizes = bucket_sizes(&c, &sm, nb, &bits, &mut sl, lo, hi, Ghost(pat@));
        match exact_layout(&sizes, nb) {
            Some((st, pos, need)) => {
                let mut buf = zeros_u16(need);
                let mut pos = pos;
                proof { lemma_buckets_empty(c, pat@, sm, nb as int, buf@, st@, pos@, lo as int); }
                let ok = scatter_range(&c, &sm, nb, &mut buf, &st, &mut pos, &bits, &mut sl, lo, hi, Ghost(pat@));
                ScanOut { buf, st, pos, ok, raised: usize::MAX }
            },
            None => failed(),
        }
    }
}

} // verus!
