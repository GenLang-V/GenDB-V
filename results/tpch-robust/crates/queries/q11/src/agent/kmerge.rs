//! Sequences of run lists: their concatenation (`cat_views`) and the facts about it.
//!
//! Layout: bucket bounds `sp[0] = kbot() <= ... <= sp[nb] = ktop()` (ghost; the inner `nb - 1` are i64 splitters
//! taken from a sample of all lists, weighted by their lengths); bucket `j` holds the entries with key in
//! `[sp[j], sp[j + 1])`. Each list has increasing keys, so bucket `j` of list `i` is the slice
//! `[cuts[i][j], cuts[i][j + 1])` (binary search). One worker task per bucket (`KBucketTask`) copies its slices into
//! buffers allocated by the calling thread, sorts them by key unless they already are in key order, combines equal
//! keys (each key lies in one bucket only, so the result is the bucket's groups), keeps the groups above the
//! threshold and sorts them by sum, descending.
//!
//! Proof: the bucket's input `bucket_seq(j)` (its slices in list order) has the same sums per key as its groups
//! (`same_runs`); the buckets together hold the multiset of all lists (`prefix_ms` grows by `bucket_ms(j)` from
//! bound `j` to `j + 1`, as in `pmerge`), so the concatenated groups have the sums of the concatenated lists
//! (`runs::lemma_rs_perm`), and their keys increase from bucket to bucket.
use vstd::prelude::*;
use vstd::multiset::Multiset;
use std::sync::Arc;
use crate::spec::numeric::abs;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask, fork_join};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::groups::*;
use crate::agent::runs::*;
use crate::agent::scan::imax;
use crate::agent::common::msort::{pairs, desc, sort_range, lemma_pairs_split, lemma_pairs_frame};
use crate::agent::common::ksort::{asc_k, sort_range_k};
use crate::agent::filter::{Sorted, ms_all, lemma_pairs_ms_split, lemma_ms_all_push};

verus! {

broadcast use vstd::multiset::group_multiset_axioms, vstd::seq_lib::group_to_multiset_ensures;

/// A bound below every key.
pub open spec fn kbot() -> int { i64::MIN as int - 1 }

/// A bound above every key.
pub open spec fn ktop() -> int { i64::MAX as int + 1 }

/// Every list is well formed with strictly increasing keys.
pub open spec fn all_strict(ls: Seq<Sorted>) -> bool {
    forall|i: int| 0 <= i < ls.len() ==> (#[trigger] ls[i]).wf() && strict(ls[i].view())
}

/// The entries of the first `t` lists, in order.
pub open spec fn cat_views(ls: Seq<Sorted>, t: int) -> Seq<(int, int)>
    decreases t,
{
    if t <= 0 { Seq::empty() } else { cat_views(ls, t - 1) + ls[t - 1].view() }
}

/// `cat_views` of the first `t` lists depends only on them.
pub proof fn lemma_cat_views_prefix(a: Seq<Sorted>, b: Seq<Sorted>, t: int)
    requires 0 <= t <= a.len(), t <= b.len(), forall|i: int| 0 <= i < t ==> a[i] == b[i],
    ensures cat_views(a, t) == cat_views(b, t),
    decreases t,
{
    if t > 0 {
        lemma_cat_views_prefix(a, b, t - 1);
    }
}

} // verus!
