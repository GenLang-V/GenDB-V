//! The digits of an LSD radix sort (11 bits, `RADIX` values per pass) and the facts about the output segments of
//! one counting pass that both radix sorts use (`aggregation::dense::radix_sort_pass` and
//! `joins::tuple_locality_sort`): segment starts increase, a position lies in exactly one segment, and the
//! output is a rearrangement of the input (`rearr`).
use vstd::prelude::*;

verus! {

pub const RADIX: usize = 2048;

#[verifier::opaque]
pub open spec fn dig(k: u32, shift: u32) -> int {
    ((k >> shift) & 0x7ff) as int
}

pub fn dig_exec(k: u32, shift: u32) -> (d: usize)
    requires shift < 32,
    ensures d as int == dig(k, shift), d < RADIX,
    no_unwind
{
    let x = (k >> shift) & 0x7ff;
    proof {
        reveal(dig);
        assert(((k >> shift) & 0x7ffu32) <= 0x7ffu32) by (bit_vector);
    }
    x as usize
}

/// `so` maps the `len` output positions injectively to input positions.
pub open spec fn rearr(so: Seq<int>, len: int) -> bool {
    &&& so.len() == len
    &&& forall|y: int| 0 <= y < len ==> 0 <= #[trigger] so[y] < len
    &&& forall|y1: int, y2: int| 0 <= y1 < len && 0 <= y2 < len && y1 != y2 ==> #[trigger] so[y1] != #[trigger] so[y2]
}

/// Output position `y` lies in the filled part of segment `q`.
pub open spec fn inseg(st: Seq<usize>, cur: Seq<usize>, q: int, y: int) -> bool {
    0 <= q < RADIX && st[q] <= y < cur[q]
}

pub proof fn lemma_mono(st: Seq<usize>, nb: int, a: int, b: int)
    requires
        st.len() == nb + 1,
        forall|q: int| 0 <= q < nb ==> #[trigger] st[q] <= st[q + 1],
        0 <= a <= b <= nb,
    ensures st[a] <= st[b],
    decreases b - a,
{
    if a < b {
        lemma_mono(st, nb, a, b - 1);
        assert(st[b - 1] <= st[b]);
    }
}

pub proof fn lemma_find_seg_rec(st: Seq<usize>, nb: int, y: int, b: int) -> (r: int)
    requires
        st.len() == nb + 1,
        forall|q: int| 0 <= q < nb ==> #[trigger] st[q] <= st[q + 1],
        0 < b <= nb,
        st[0] <= y < st[b],
    ensures 0 <= r < b, st[r] <= y < st[r + 1],
    decreases b,
{
    if st[b - 1] <= y {
        b - 1
    } else {
        lemma_find_seg_rec(st, nb, y, b - 1)
    }
}

pub proof fn lemma_seg_disj(st: Seq<usize>, nb: int, b2: int, b: int, y: int)
    requires
        st.len() == nb + 1,
        forall|q: int| 0 <= q < nb ==> #[trigger] st[q] <= st[q + 1],
        0 <= b2 < nb,
        0 <= b < nb,
        b2 != b,
        st[b2] <= y < st[b2 + 1],
    ensures
        !(st[b] <= y < st[b + 1]),
{
    if b2 < b {
        lemma_mono(st, nb, b2 + 1, b);
    } else {
        lemma_mono(st, nb, b + 1, b2);
    }
}

pub fn st_get(cnt: &Vec<usize>, i: usize, Ghost(st): Ghost<Seq<usize>>) -> (r: usize)
    requires cnt@ == st, i < st.len(),
    ensures r == st[i as int],
    no_unwind
{
    cnt[i]
}

} // verus!
