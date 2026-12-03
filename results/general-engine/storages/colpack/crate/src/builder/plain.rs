//! Plain text columns (ported from the admitted `narrowpack` builder): a source text column as the flat access reads
//! it, one row's bytes, and its offsets rebased to 0 as U32 (bytes that fit) or I64.
use vstd::prelude::*;

verus! {

/// A source text column of `n` rows as the flat access reads it: `n + 1` offsets, the first non-negative, not
/// decreasing, and the bytes from the first offset to the last.
pub open spec fn src_text_ok(o: Seq<i64>, b: Seq<u8>, n: int) -> bool {
    &&& o.len() == n + 1
    &&& 0 <= o[0]
    &&& forall|x: int, y: int| 0 <= x <= y < o.len() ==> o[x] <= o[y]
    &&& b.len() == o[n] - o[0]
}

/// Row `i` of a source text column.
pub open spec fn src_text(o: Seq<i64>, b: Seq<u8>, i: int) -> Seq<u8> {
    b.subrange(o[i] - o[0], o[i + 1] - o[0])
}

/// The bytes of row `i` of a source text column (no copy).
pub fn src_row<'a>(o: &[i64], b: &'a [u8], i: usize) -> (r: &'a [u8])
    requires
        src_text_ok(o@, b@, o@.len() - 1),
        i + 1 < o@.len(),
    ensures
        r@ == src_text(o@, b@, i as int),
{
    let n = o.len() - 1;
    let size = b.len();
    assert(o@[0] <= o@[i as int] <= o@[i + 1] <= o@[n as int]);
    let first = o[0];
    let lo = o[i] - first;
    let hi = o[i + 1] - first;
    assert(0 <= lo <= hi <= size);
    let (lo, hi) = (lo as usize, hi as usize);
    vstd::slice::slice_subrange(b, lo, hi)
}

/// The offsets of a source text column rebased to 0, as U32 (the bytes fit U32 offsets).
pub fn rebase_u32(o: &[i64], b: &[u8]) -> (r: Vec<u32>)
    requires
        o@.len() >= 1,
        src_text_ok(o@, b@, o@.len() - 1),
        b@.len() <= u32::MAX,
    ensures
        r@.len() == o@.len(),
        forall|i: int| 0 <= i < o@.len() ==> #[trigger] r@[i] as int == o@[i] - o@[0],
{
    let m = o.len();
    let first = o[0];
    let mut r: Vec<u32> = Vec::with_capacity(m);
    let mut i: usize = 0;
    while i < m
        invariant
            m == o@.len(),
            m >= 1,
            first == o@[0],
            src_text_ok(o@, b@, m - 1),
            b@.len() <= u32::MAX,
            i <= m,
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] r@[j] as int == o@[j] - o@[0],
        decreases m - i,
    {
        assert(o@[0] <= o@[i as int] <= o@[m - 1]);
        r.push((o[i] - first) as u32);
        i += 1;
    }
    r
}

/// The offsets of a source text column rebased to 0, as I64.
pub fn rebase_i64(o: &[i64], b: &[u8]) -> (r: Vec<i64>)
    requires
        o@.len() >= 1,
        src_text_ok(o@, b@, o@.len() - 1),
    ensures
        r@.len() == o@.len(),
        forall|i: int| 0 <= i < o@.len() ==> #[trigger] r@[i] as int == o@[i] - o@[0],
{
    let m = o.len();
    let first = o[0];
    let mut r: Vec<i64> = Vec::with_capacity(m);
    let mut i: usize = 0;
    while i < m
        invariant
            m == o@.len(),
            m >= 1,
            first == o@[0],
            src_text_ok(o@, b@, m - 1),
            i <= m,
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] r@[j] as int == o@[j] - o@[0],
        decreases m - i,
    {
        assert(o@[0] <= o@[i as int]);
        r.push(o[i] - first);
        i += 1;
    }
    r
}

/// Rebased offsets hold the source rows: offsets `r` with `r[i] == o[i] - o[0]` over a copy of the bytes.
pub proof fn lemma_rebased_rows(o: Seq<i64>, b: Seq<u8>, n: int, r: Seq<int>)
    requires
        src_text_ok(o, b, n),
        r.len() == n + 1,
        forall|i: int| 0 <= i <= n ==> #[trigger] r[i] == o[i] - o[0],
    ensures
        forall|i: int| 0 <= i < n ==> 0 <= #[trigger] r[i] <= r[i + 1] <= b.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] b.subrange(r[i], r[i + 1]) == src_text(o, b, i),
{
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] r[i] <= r[i + 1] <= b.len() by {
        assert(o[0] <= o[i] <= o[i + 1] <= o[n]);
        assert(r[i] == o[i] - o[0] && r[i + 1] == o[i + 1] - o[0]);
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] b.subrange(r[i], r[i + 1]) == src_text(o, b, i) by {
        assert(r[i] == o[i] - o[0] && r[i + 1] == o[i + 1] - o[0]);
    }
}

} // verus!
