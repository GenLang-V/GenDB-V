//! HAVING and ORDER BY over group tables: a worker task keeps the (sum, key) pairs of one table whose sum exceeds the
//! threshold and sorts them by sum, descending (`FilterTask`); the calling thread merges sorted lists bottom-up
//! between two buffers (`merge_all`: the lists become runs of one buffer, adjacent runs are merged level by level,
//! `merge_level`). The multiset of pairs is kept throughout (`ms_all`).
use vstd::prelude::*;
use vstd::multiset::Multiset;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::groups::{above, lemma_above};
use crate::agent::common::msort::{pairs, desc, merge_ranges, sort_range, copy_range, lemma_pairs_push, lemma_pairs_frame, lemma_pairs_split};

verus! {

/// A sorted list: the pairs `(v[i], k[i])` for `i < n`.
pub struct Sorted {
    pub v: Vec<i128>,
    pub k: Vec<i64>,
    pub n: usize,
}

impl Sorted {
    pub open spec fn wf(&self) -> bool {
        self.v@.len() == self.k@.len() && self.n <= self.v@.len()
    }

    pub open spec fn view(&self) -> Seq<(int, int)> {
        pairs(self.v@, self.k@, 0, self.n as int)
    }
}

// ------------------------------------------------------------------------------------------ merging

/// The multiset of all pairs of a sequence of sorted lists.
pub open spec fn ms_all(s: Seq<Sorted>) -> Multiset<(int, int)>
    decreases s.len(),
{
    if s.len() == 0 { Multiset::empty() } else { ms_all(s.drop_last()).add(s.last().view().to_multiset()) }
}

/// The first list and the rest.
pub proof fn lemma_ms_all_first(s: Seq<Sorted>)
    requires s.len() > 0,
    ensures ms_all(s) == s[0].view().to_multiset().add(ms_all(s.drop_first())),
    decreases s.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if s.len() == 1 {
        assert(s.drop_last() =~= Seq::<Sorted>::empty());
        assert(s.drop_first() =~= Seq::<Sorted>::empty());
        assert(ms_all(s) =~= s[0].view().to_multiset().add(ms_all(s.drop_first())));
    } else {
        lemma_ms_all_first(s.drop_last());
        assert(s.drop_last().drop_first() =~= s.drop_first().drop_last());
        assert(s.drop_first().last() == s.last());
        assert(s.drop_last()[0] == s[0]);
        assert(ms_all(s) =~= s[0].view().to_multiset().add(ms_all(s.drop_first())));
    }
}

/// One more list.
pub proof fn lemma_ms_all_push(s: Seq<Sorted>, x: Sorted)
    ensures ms_all(s.push(x)) == ms_all(s).add(x.view().to_multiset()),
{
    assert(s.push(x).drop_last() =~= s);
}

/// Every list is well formed and sorted.
pub open spec fn all_sorted(s: Seq<Sorted>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).wf() && desc(s[i].view())
}

/// The number of pairs of a sequence of sorted lists.
pub open spec fn n_all(s: Seq<Sorted>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { n_all(s.drop_last()) + s.last().n }
}

/// The multiset of all pairs has `n_all` elements.
pub proof fn lemma_n_all(s: Seq<Sorted>)
    requires forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).wf(),
    ensures ms_all(s).len() == n_all(s),
    decreases s.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms, vstd::seq_lib::group_to_multiset_ensures;
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).wf() by {
            assert(d[i] == s[i]);
        }
        lemma_n_all(d);
        assert(s.last() == s[s.len() - 1]);
        assert(s.last().view().len() == s.last().n);
    }
}

/// Copy the first `n` pairs of `(sv, sk)` to `[off, off + n)` of `(dv, dk)`, leaving everything else unchanged.
pub fn copy_to(sv: &Vec<i128>, sk: &Vec<i64>, n: usize, dv: &mut Vec<i128>, dk: &mut Vec<i64>, off: usize)
    requires
        n <= sv@.len(), n <= sk@.len(), off + n <= old(dv)@.len(), old(dv)@.len() == old(dk)@.len(),
        off + n <= usize::MAX,
    ensures
        final(dv)@.len() == old(dv)@.len(), final(dk)@.len() == old(dk)@.len(),
        pairs(final(dv)@, final(dk)@, off as int, off + n) == pairs(sv@, sk@, 0, n as int),
        forall|i: int| 0 <= i < final(dv)@.len() && !(off <= i < off + n) ==> final(dv)@[i] == old(dv)@[i] && final(dk)@[i] == old(dk)@[i],
{
    let ghost dv0 = dv@;
    let ghost dk0 = dk@;
    let mut i: usize = 0;
    while i < n
        invariant
            n <= sv@.len(), n <= sk@.len(), off + n <= dv@.len(), dv@.len() == dk@.len(), i <= n,
            off + n <= usize::MAX,
            dv@.len() == dv0.len(), dk@.len() == dk0.len(),
            forall|j: int| 0 <= j < i ==> dv@[off + j] == sv@[j] && dk@[off + j] == sk@[j],
            forall|j: int| 0 <= j < dv@.len() && !(off <= j < off + i) ==> dv@[j] == dv0[j] && dk@[j] == dk0[j],
        decreases n - i,
    {
        assert(off + i < dv@.len());
        dv[off + i] = sv[i];
        dk[off + i] = sk[i];
        i = i + 1;
    }
    assert(pairs(dv@, dk@, off as int, off + n) =~= pairs(sv@, sk@, 0, n as int));
}

/// The multiset of pairs of adjacent ranges.
pub proof fn lemma_pairs_ms_split(v: Seq<i128>, k: Seq<i64>, lo: int, mid: int, hi: int)
    requires 0 <= lo <= mid <= hi <= v.len(), hi <= k.len(),
    ensures pairs(v, k, lo, hi).to_multiset() == pairs(v, k, lo, mid).to_multiset().add(pairs(v, k, mid, hi).to_multiset()),
{
    lemma_pairs_split(v, k, lo, mid, hi);
    vstd::seq_lib::lemma_multiset_commutative(pairs(v, k, lo, mid), pairs(v, k, mid, hi));
}

/// The counts of a prefix of lists.
pub proof fn lemma_n_all_take(s: Seq<Sorted>, t: int)
    requires 0 < t <= s.len(),
    ensures n_all(s.take(t)) == n_all(s.take(t - 1)) + s[t - 1].n,
{
    assert(s.take(t).drop_last() =~= s.take(t - 1));
    assert(s.take(t).last() == s[t - 1]);
}

/// The count of a prefix is at most the count of all lists.
pub proof fn lemma_n_all_mono(s: Seq<Sorted>, t: int)
    requires 0 <= t <= s.len(),
    ensures n_all(s.take(t)) <= n_all(s),
    decreases s.len() - t,
{
    if t < s.len() {
        lemma_n_all_mono(s, t + 1);
        lemma_n_all_take(s, t + 1);
    } else {
        assert(s.take(t) =~= s);
    }
}

/// Cumulative counts do not decrease.
proof fn lemma_bounds_mono(bnd: Seq<usize>, s: Seq<Sorted>)
    requires bnd.len() == s.len() + 1, forall|a: int| 0 <= a < s.len() ==> #[trigger] bnd[a + 1] == bnd[a] + s[a].n,
    ensures forall|a: int, b: int| 0 <= a <= b < bnd.len() ==> #[trigger] bnd[a] <= #[trigger] bnd[b],
{
    assert forall|a: int, b: int| 0 <= a <= b < bnd.len() implies #[trigger] bnd[a] <= #[trigger] bnd[b] by {
        lemma_bounds_step(bnd, s, a, b);
    }
}

proof fn lemma_bounds_step(bnd: Seq<usize>, s: Seq<Sorted>, a: int, b: int)
    requires
        bnd.len() == s.len() + 1, forall|i: int| 0 <= i < s.len() ==> #[trigger] bnd[i + 1] == bnd[i] + s[i].n,
        0 <= a <= b < bnd.len(),
    ensures bnd[a] <= bnd[b],
    decreases b - a,
{
    if a < b {
        lemma_bounds_step(bnd, s, a, b - 1);
        let i = b - 1;
        assert(bnd[i + 1] == bnd[i] + s[i].n);
    }
}

} // verus!
