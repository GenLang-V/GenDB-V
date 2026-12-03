//! Top `TOPK` candidates by `o_totalprice DESC, o_orderdate` (`answer::row_cmp` on price and stored date), by value.
//!
//! `topk_of(all, sel)`: `sel` holds `min(|all|, TOPK)` distinct candidates of `all`, sorted by `ccmp`; when `all` has
//! at most `TOPK` candidates every one is selected; and every selected candidate sorts no later than every
//! unselected one. A `TopBuf` keeps such a selection of the candidates seen so far in `TOPK` preallocated slots
//! (`insert` is `no_unwind`, so worker tasks use it): a new candidate enters after every selected candidate that
//! does not sort after it, and when the buffer is full the last one leaves. Selections of disjoint blocks merge:
//! feeding only a block's own selection into a running selection gives a selection of the whole (`lemma_block`).
use vstd::prelude::*;
use vstd::set_lib::*;
use crate::agent::answer::row_cmp;

verus! {

/// Rows the statement returns at most (`LIMIT 100`).
pub const TOPK: usize = 100;

/// One output candidate: an orders row `o`, its quantity sum (scale 2), and the ORDER BY values (total price
/// coefficient, stored date).
#[derive(Clone, Copy)]
pub struct Cand {
    pub o: usize,
    pub sum: i128,
    pub price: i128,
    pub date: i32,
}

/// The ORDER BY comparison of two candidates.
pub open spec fn ccmp(x: Cand, y: Cand) -> int {
    row_cmp(x.price as int, x.date as int, y.price as int, y.date as int)
}

/// `x` sorts strictly before `y`.
#[inline(always)]
pub fn before(x: &Cand, y: &Cand) -> (b: bool)
    ensures b == (ccmp(*x, *y) < 0),
    no_unwind
{
    x.price > y.price || (x.price == y.price && x.date < y.date)
}

/// `row_cmp` is antisymmetric and transitive.
pub proof fn lemma_ccmp(x: Cand, y: Cand, z: Cand)
    ensures
        ccmp(x, y) == -ccmp(y, x),
        ccmp(x, x) == 0,
        ccmp(x, y) <= 0 && ccmp(y, z) <= 0 ==> ccmp(x, z) <= 0,
        ccmp(x, y) < 0 && ccmp(y, z) <= 0 ==> ccmp(x, z) < 0,
        ccmp(x, y) <= 0 && ccmp(y, z) < 0 ==> ccmp(x, z) < 0,
{
}

/// `min(n, TOPK)`.
pub open spec fn kmin(n: int) -> int { if n <= TOPK { n } else { TOPK as int } }

/// `sel` is a sorted top-`TOPK` selection of `all` (see the module header).
pub open spec fn topk_of(all: Seq<Cand>, sel: Seq<Cand>) -> bool {
    &&& sel.len() == kmin(all.len() as int)
    &&& sel.no_duplicates()
    &&& forall|a: int| 0 <= a < sel.len() ==> all.contains(#[trigger] sel[a])
    &&& forall|a: int, b: int| 0 <= a < b < sel.len() ==> ccmp(sel[a], sel[b]) <= 0
    &&& all.len() <= TOPK ==> forall|x: Cand| #[trigger] all.contains(x) ==> sel.contains(x)
    &&& forall|x: Cand, a: int| all.contains(x) && !sel.contains(x) && 0 <= a < sel.len() ==> #[trigger] ccmp(sel[a], x) <= 0
}

/// The empty selection of no candidate.
pub proof fn lemma_topk_empty()
    ensures topk_of(Seq::<Cand>::empty(), Seq::<Cand>::empty()),
{
}

/// The selected candidate at `a` sorts no later than every selected candidate after it, and the last one sorts
/// no earlier than every selected candidate.
proof fn lemma_sorted_last(sel: Seq<Cand>)
    requires sel.len() > 0, forall|a: int, b: int| 0 <= a < b < sel.len() ==> ccmp(sel[a], sel[b]) <= 0,
    ensures forall|a: int| 0 <= a < sel.len() ==> ccmp(#[trigger] sel[a], sel[sel.len() - 1]) <= 0,
{
    assert forall|a: int| 0 <= a < sel.len() implies ccmp(#[trigger] sel[a], sel[sel.len() - 1]) <= 0 by {
        if a == sel.len() - 1 {
            lemma_ccmp(sel[a], sel[a], sel[a]);
        }
    }
}

/// The members of `all.push(x)`.
pub proof fn lemma_push_contains(all: Seq<Cand>, x: Cand)
    ensures forall|y: Cand| #[trigger] all.push(x).contains(y) <==> (all.contains(y) || y == x),
{
    let all2 = all.push(x);
    assert forall|y: Cand| #[trigger] all2.contains(y) <==> (all.contains(y) || y == x) by {
        if all2.contains(y) {
            let t = choose|t: int| 0 <= t < all2.len() && all2[t] == y;
            if t < all.len() { assert(all[t] == y); }
        }
        if all.contains(y) {
            let t = choose|t: int| 0 <= t < all.len() && all[t] == y;
            assert(all2[t] == y);
        }
        if y == x { assert(all2[all.len() as int] == y); }
    }
}

/// Inserting `x` (not selected) at `p` of a sorted selection, after every candidate that does not sort after it
/// and before every one that does: a sorted sequence without duplicates of the old members and `x`.
proof fn lemma_ins(sel: Seq<Cand>, x: Cand, p: int)
    requires
        sel.no_duplicates(), !sel.contains(x),
        forall|a: int, b: int| 0 <= a < b < sel.len() ==> ccmp(sel[a], sel[b]) <= 0,
        0 <= p <= sel.len(),
        forall|a: int| p <= a < sel.len() ==> ccmp(x, #[trigger] sel[a]) < 0,
        p > 0 ==> ccmp(sel[p - 1], x) <= 0,
    ensures ({
        let ins = sel.insert(p, x);
        &&& ins.len() == sel.len() + 1
        &&& forall|a: int, b: int| 0 <= a < b < ins.len() ==> ccmp(ins[a], ins[b]) <= 0
        &&& ins.no_duplicates()
        &&& forall|y: Cand| #[trigger] ins.contains(y) <==> (sel.contains(y) || y == x)
    }),
{
    let ins = sel.insert(p, x);
    assert(forall|a: int| 0 <= a < p ==> ins[a] == sel[a]);
    assert(ins[p] == x);
    assert(forall|a: int| p < a < ins.len() ==> ins[a] == sel[a - 1]);
    assert forall|a: int| 0 <= a < p implies ccmp(#[trigger] sel[a], x) <= 0 by {
        if a < p - 1 {
            lemma_ccmp(sel[a], sel[p - 1], x);
        }
    }
    assert forall|a: int, b: int| 0 <= a < b < ins.len() implies ccmp(ins[a], ins[b]) <= 0 by {
        if b < p {
        } else if b == p {
        } else if a < p {
            lemma_ccmp(sel[a], x, sel[b - 1]);
        } else if a == p {
        } else {
        }
    }
    assert(ins.no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < ins.len() && 0 <= b < ins.len() && a != b implies ins[a] != ins[b] by {
            if a == p {
                assert(sel.contains(ins[b]));
            } else if b == p {
                assert(sel.contains(ins[a]));
            }
        }
    }
    assert forall|y: Cand| #[trigger] ins.contains(y) <==> (sel.contains(y) || y == x) by {
        if ins.contains(y) {
            let t = choose|t: int| 0 <= t < ins.len() && ins[t] == y;
            if t < p { assert(sel[t] == y); } else if t > p { assert(sel[t - 1] == y); }
        }
        if sel.contains(y) {
            let t = choose|t: int| 0 <= t < sel.len() && sel[t] == y;
            if t < p { assert(ins[t] == y); } else { assert(ins[t + 1] == y); }
        }
        if y == x { assert(ins[p] == y); }
    }
}

/// Candidate `x` (not seen before) enters at position `p`: after every selected candidate that does not sort
/// after it, before every one that does; when the selection was full, its last candidate leaves.
pub proof fn lemma_enter(all: Seq<Cand>, sel: Seq<Cand>, x: Cand, p: int)
    requires
        topk_of(all, sel), !all.contains(x),
        0 <= p <= sel.len(),
        sel.len() == TOPK ==> p < TOPK,
        forall|a: int| p <= a < sel.len() ==> ccmp(x, #[trigger] sel[a]) < 0,
        p > 0 ==> ccmp(sel[p - 1], x) <= 0,
    ensures ({
        let ins = sel.insert(p, x);
        topk_of(all.push(x), if sel.len() == TOPK { ins.drop_last() } else { ins })
    }),
{
    assert(!sel.contains(x)) by {
        if sel.contains(x) {
            let t = choose|t: int| 0 <= t < sel.len() && sel[t] == x;
            assert(all.contains(sel[t]));
        }
    }
    lemma_ins(sel, x, p);
    lemma_push_contains(all, x);
    if sel.len() < TOPK {
        lemma_enter_room(all, sel, x, p);
    } else {
        lemma_enter_full(all, sel, x, p);
    }
}

/// `lemma_enter` when the selection has room: every candidate is selected.
proof fn lemma_enter_room(all: Seq<Cand>, sel: Seq<Cand>, x: Cand, p: int)
    requires
        topk_of(all, sel), !all.contains(x), sel.len() < TOPK, 0 <= p <= sel.len(),
        ({
            let ins = sel.insert(p, x);
            &&& ins.len() == sel.len() + 1
            &&& forall|a: int, b: int| 0 <= a < b < ins.len() ==> ccmp(ins[a], ins[b]) <= 0
            &&& ins.no_duplicates()
            &&& forall|y: Cand| #[trigger] ins.contains(y) <==> (sel.contains(y) || y == x)
        }),
        forall|y: Cand| #[trigger] all.push(x).contains(y) <==> (all.contains(y) || y == x),
    ensures topk_of(all.push(x), sel.insert(p, x)),
{
    let all2 = all.push(x);
    let ins = sel.insert(p, x);
    assert(all.len() <= TOPK);
    assert forall|a: int| 0 <= a < ins.len() implies all2.contains(#[trigger] ins[a]) by {
        assert(ins.contains(ins[a]));
    }
    assert forall|y: Cand| #[trigger] all2.contains(y) implies ins.contains(y) by {
        if y != x {
            assert(all.contains(y));
            assert(sel.contains(y));
        }
    }
}

/// `lemma_enter` when the selection is full: the old last candidate leaves.
proof fn lemma_enter_full(all: Seq<Cand>, sel: Seq<Cand>, x: Cand, p: int)
    requires
        topk_of(all, sel), !all.contains(x), sel.len() == TOPK, 0 <= p < TOPK,
        forall|a: int| p <= a < sel.len() ==> ccmp(x, #[trigger] sel[a]) < 0,
        ({
            let ins = sel.insert(p, x);
            &&& ins.len() == sel.len() + 1
            &&& forall|a: int, b: int| 0 <= a < b < ins.len() ==> ccmp(ins[a], ins[b]) <= 0
            &&& ins.no_duplicates()
            &&& forall|y: Cand| #[trigger] ins.contains(y) <==> (sel.contains(y) || y == x)
        }),
        forall|y: Cand| #[trigger] all.push(x).contains(y) <==> (all.contains(y) || y == x),
    ensures topk_of(all.push(x), sel.insert(p, x).drop_last()),
{
    let all2 = all.push(x);
    let ins = sel.insert(p, x);
    let out = ins.drop_last();
    let last = sel[sel.len() - 1];
    assert(ins[ins.len() - 1] == last);
    assert(forall|a: int| 0 <= a < out.len() ==> out[a] == ins[a]);
    assert forall|a: int| 0 <= a < out.len() implies all2.contains(#[trigger] out[a]) by {
        assert(ins.contains(ins[a]));
    }
    assert forall|a: int, b: int| 0 <= a < b < out.len() implies ccmp(out[a], out[b]) <= 0 by {
        assert(out[a] == ins[a] && out[b] == ins[b]);
    }
    assert(out.no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < out.len() && 0 <= b < out.len() && a != b implies out[a] != out[b] by {
            assert(out[a] == ins[a] && out[b] == ins[b]);
        }
    }
    // every kept candidate sorts no later than the old last one
    assert forall|a: int| 0 <= a < out.len() implies ccmp(#[trigger] out[a], last) <= 0 by {
        assert(out[a] == ins[a]);
        assert(ccmp(ins[a], ins[ins.len() - 1]) <= 0);
    }
    lemma_sorted_last(sel);
    assert forall|y: Cand, a: int| all2.contains(y) && !out.contains(y) && 0 <= a < out.len() implies #[trigger] ccmp(out[a], y) <= 0 by {
        if y != last {
            assert(!ins.contains(y)) by {
                if ins.contains(y) {
                    let t = choose|t: int| 0 <= t < ins.len() && ins[t] == y;
                    if t < out.len() { assert(out[t] == y); }
                }
            }
            assert(y != x);
            assert(all.contains(y) && !sel.contains(y));
            assert(ccmp(sel[sel.len() - 1], y) <= 0);
            lemma_ccmp(out[a], last, y);
        }
    }
}

/// Candidate `x` (not seen before) is skipped when the selection is full and its last candidate sorts no later.
pub proof fn lemma_skip(all: Seq<Cand>, sel: Seq<Cand>, x: Cand)
    requires topk_of(all, sel), !all.contains(x), sel.len() == TOPK, ccmp(sel[sel.len() - 1], x) <= 0,
    ensures topk_of(all.push(x), sel),
{
    let all2 = all.push(x);
    lemma_sorted_last(sel);
    lemma_push_contains(all, x);
    assert forall|a: int| 0 <= a < sel.len() implies all2.contains(#[trigger] sel[a]) by {
        assert(all.contains(sel[a]));
    }
    assert forall|y: Cand, a: int| all2.contains(y) && !sel.contains(y) && 0 <= a < sel.len() implies #[trigger] ccmp(sel[a], y) <= 0 by {
        if y == x {
            lemma_ccmp(sel[a], sel[sel.len() - 1], x);
        }
    }
}

/// Merge: a selection `c` of `a ++ sb`, where `sb` is a selection of a block `b` disjoint from `a`, is a selection
/// of `a ++ b`. (A candidate of `b` left out of `sb` sorts no earlier than all `TOPK` candidates of `sb`; were one
/// selected candidate of `c` to sort after it, every candidate of `sb` would be in `c` too, `TOPK + 1` in all.)
pub proof fn lemma_block(a: Seq<Cand>, b: Seq<Cand>, sb: Seq<Cand>, c: Seq<Cand>)
    requires
        topk_of(a + sb, c), topk_of(b, sb),
        forall|x: Cand| a.contains(x) ==> !b.contains(x),
    ensures topk_of(a + b, c),
{
    let asb = a + sb;
    let ab = a + b;
    assert forall|y: Cand| #[trigger] asb.contains(y) <==> (a.contains(y) || sb.contains(y)) by {
        if asb.contains(y) {
            let t = choose|t: int| 0 <= t < asb.len() && asb[t] == y;
            if t < a.len() { assert(a[t] == y); } else { assert(sb[t - a.len()] == y); }
        }
        if a.contains(y) {
            let t = choose|t: int| 0 <= t < a.len() && a[t] == y;
            assert(asb[t] == y);
        }
        if sb.contains(y) {
            let t = choose|t: int| 0 <= t < sb.len() && sb[t] == y;
            assert(asb[a.len() + t] == y);
        }
    }
    assert forall|y: Cand| #[trigger] ab.contains(y) <==> (a.contains(y) || b.contains(y)) by {
        if ab.contains(y) {
            let t = choose|t: int| 0 <= t < ab.len() && ab[t] == y;
            if t < a.len() { assert(a[t] == y); } else { assert(b[t - a.len()] == y); }
        }
        if a.contains(y) {
            let t = choose|t: int| 0 <= t < a.len() && a[t] == y;
            assert(ab[t] == y);
        }
        if b.contains(y) {
            let t = choose|t: int| 0 <= t < b.len() && b[t] == y;
            assert(ab[a.len() + t] == y);
        }
    }
    // lengths: min(K, |a| + min(K, |b|)) = min(K, |a| + |b|)
    assert(c.len() == kmin(ab.len() as int));
    assert forall|i: int| 0 <= i < c.len() implies ab.contains(#[trigger] c[i]) by {
        assert(asb.contains(c[i]));
        if sb.contains(c[i]) {
            let t = choose|t: int| 0 <= t < sb.len() && sb[t] == c[i];
            assert(b.contains(sb[t]));
        }
    }
    if ab.len() <= TOPK {
        assert forall|y: Cand| #[trigger] ab.contains(y) implies c.contains(y) by {
            if b.contains(y) {
                assert(sb.contains(y));
            }
            assert(asb.contains(y));
        }
    }
    assert forall|y: Cand, i: int| ab.contains(y) && !c.contains(y) && 0 <= i < c.len() implies #[trigger] ccmp(c[i], y) <= 0 by {
        if asb.contains(y) {
        } else {
            // y is a candidate of b left out of sb
            assert(b.contains(y) && !sb.contains(y));
            assert(sb.len() == TOPK) by {
                if b.len() <= TOPK { assert(sb.contains(y)); }
            }
            if ccmp(c[i], y) > 0 {
                // every candidate of sb is in c, and c[i] is not in sb
                assert forall|s: Cand| #[trigger] sb.contains(s) implies c.contains(s) by {
                    let t = choose|t: int| 0 <= t < sb.len() && sb[t] == s;
                    assert(ccmp(sb[t], y) <= 0);
                    if !c.contains(s) {
                        assert(asb.contains(s));
                        assert(ccmp(c[i], s) <= 0);
                        lemma_ccmp(c[i], s, y);
                    }
                }
                assert(!sb.contains(c[i])) by {
                    if sb.contains(c[i]) {
                        let t = choose|t: int| 0 <= t < sb.len() && sb[t] == c[i];
                        assert(ccmp(sb[t], y) <= 0);
                    }
                }
                lemma_card_contradiction(sb, c, c[i]);
            }
        }
    }
}

/// No selection of at most `TOPK` holds the `TOPK` distinct candidates of `sb` and one more.
proof fn lemma_card_contradiction(sb: Seq<Cand>, c: Seq<Cand>, extra: Cand)
    requires
        sb.len() == TOPK, sb.no_duplicates(), c.no_duplicates(), c.len() <= TOPK,
        forall|s: Cand| #[trigger] sb.contains(s) ==> c.contains(s),
        c.contains(extra), !sb.contains(extra),
    ensures false,
{
    let s1 = sb.to_set().insert(extra);
    let s2 = c.to_set();
    sb.unique_seq_to_set();
    c.unique_seq_to_set();
    assert(s1.subset_of(s2)) by {
        assert forall|y: Cand| s1.contains(y) implies s2.contains(y) by {
            if y != extra {
                assert(sb.to_set().contains(y));
                assert(sb.contains(y));
            }
        }
    }
    assert(!sb.to_set().contains(extra));
    assert(s1.len() == TOPK + 1);
    lemma_len_subset(s1, s2);
}

/// A selection of the candidates seen so far, in `TOPK` preallocated slots (best first).
pub struct TopBuf {
    pub slots: Vec<Cand>,
    pub m: usize,
}

/// The buffer's selection.
pub open spec fn tb_view(t: TopBuf) -> Seq<Cand> { t.slots@.subrange(0, t.m as int) }

/// The buffer's shape.
pub open spec fn tb_wf(t: TopBuf) -> bool { t.slots@.len() == TOPK && t.m <= TOPK }

impl TopBuf {
    /// An empty buffer (calling thread; allocates).
    pub fn new() -> (t: TopBuf)
        ensures tb_wf(t), tb_view(t) == Seq::<Cand>::empty(),
    {
        let mut slots: Vec<Cand> = Vec::with_capacity(TOPK);
        let mut i: usize = 0;
        while i < TOPK
            invariant i <= TOPK, slots@.len() == i,
            decreases TOPK - i,
        {
            slots.push(Cand { o: 0, sum: 0, price: 0, date: 0 });
            i = i + 1;
        }
        TopBuf { slots, m: 0 }
    }

    /// Offer candidate `x`, not seen before.
    pub fn insert(&mut self, x: Cand, Ghost(all): Ghost<Seq<Cand>>)
        requires tb_wf(*old(self)), topk_of(all, tb_view(*old(self))), !all.contains(x),
        ensures tb_wf(*final(self)), topk_of(all.push(x), tb_view(*final(self))),
        no_unwind
    {
        let ghost sel = tb_view(*self);
        let m = self.m;
        if m == TOPK && !before(&x, &self.slots[TOPK - 1]) {
            proof {
                assert(sel[sel.len() - 1] == self.slots@[TOPK - 1]);
                lemma_ccmp(sel[sel.len() - 1], x, x);
                lemma_skip(all, sel, x);
            }
            return;
        }
        // the position after every selected candidate that does not sort after x
        let mut p: usize = m;
        while p > 0 && before(&x, &self.slots[p - 1])
            invariant
                p <= m, m == self.m, tb_wf(*self), sel == tb_view(*self),
                forall|a: int| p <= a < m ==> ccmp(x, #[trigger] sel[a]) < 0,
            decreases p,
        {
            proof { assert(sel[p - 1] == self.slots@[p - 1]); }
            p = p - 1;
        }
        proof {
            if p > 0 {
                assert(sel[p - 1] == self.slots@[p - 1]);
                lemma_ccmp(sel[p - 1], x, x);
            }
            if m == TOPK {
                assert(ccmp(x, sel[TOPK - 1]) < 0);
                assert(p < TOPK);
            }
            lemma_enter(all, sel, x, p as int);
        }
        // shift slots p .. last one place right (the last slot of a full buffer is dropped), then put x at p
        let last = if m < TOPK { m } else { TOPK - 1 };
        let mut q: usize = last;
        while q > p
            invariant
                p <= q <= last, last < TOPK, m == self.m, self.slots@.len() == TOPK,
                last == (if m < TOPK { m } else { (TOPK - 1) as usize }),
                forall|a: int| 0 <= a < p ==> self.slots@[a] == sel[a],
                forall|a: int| p <= a <= q && a < m ==> self.slots@[a] == sel[a],
                forall|a: int| q < a <= last ==> self.slots@[a] == sel[a - 1],
            decreases q,
        {
            let y = self.slots[q - 1];
            self.slots[q] = y;
            q = q - 1;
        }
        self.slots[p] = x;
        if m < TOPK {
            self.m = m + 1;
        }
        proof {
            let ins = sel.insert(p as int, x);
            let want = if m == TOPK { ins.drop_last() } else { ins };
            assert(tb_view(*self) =~= want);
        }
    }

    /// The selection as a vector (calling thread).
    pub fn to_vec(&self) -> (v: Vec<Cand>)
        requires tb_wf(*self),
        ensures v@ == tb_view(*self),
    {
        let m = self.m;
        let mut v: Vec<Cand> = Vec::with_capacity(m);
        let mut i: usize = 0;
        while i < m
            invariant m == self.m, tb_wf(*self), i <= m, v@ == self.slots@.subrange(0, i as int),
            decreases m - i,
        {
            v.push(self.slots[i]);
            i = i + 1;
            proof { assert(v@ =~= self.slots@.subrange(0, i as int)); }
        }
        v
    }
}

/// Feed the candidates of `sb` (a selection of a block `b` disjoint from `a`) into a buffer holding a selection of
/// `a`: the buffer then holds a selection of `a ++ b`.
pub fn merge_block(t: &mut TopBuf, sb: &Vec<Cand>, Ghost(a): Ghost<Seq<Cand>>, Ghost(b): Ghost<Seq<Cand>>)
    requires
        tb_wf(*old(t)), topk_of(a, tb_view(*old(t))), topk_of(b, sb@),
        forall|x: Cand| a.contains(x) ==> !b.contains(x),
    ensures tb_wf(*final(t)), topk_of(a + b, tb_view(*final(t))),
{
    let n = sb.len();
    let mut i: usize = 0;
    let ghost s = sb@;
    proof {
        assert(a + s.subrange(0, 0) =~= a);
    }
    while i < n
        invariant
            n == s.len(), s == sb@, i <= n, tb_wf(*t), topk_of(b, s),
            forall|x: Cand| a.contains(x) ==> !b.contains(x),
            topk_of(a + s.subrange(0, i as int), tb_view(*t)),
        decreases n - i,
    {
        let x = sb[i];
        let ghost seen = a + s.subrange(0, i as int);
        proof {
            assert(b.contains(s[i as int]));
            assert(!seen.contains(x)) by {
                if seen.contains(x) {
                    let u = choose|u: int| 0 <= u < seen.len() && seen[u] == x;
                    if u < a.len() {
                        assert(a.contains(a[u]));
                    } else {
                        assert(s[u - a.len()] == x);
                        assert(s.no_duplicates());
                    }
                }
            }
        }
        t.insert(x, Ghost(seen));
        proof {
            assert(seen.push(x) =~= a + s.subrange(0, i + 1));
        }
        i = i + 1;
    }
    proof {
        assert(s.subrange(0, n as int) =~= s);
        lemma_block(a, b, s, tb_view(*t));
    }
}

} // verus!
