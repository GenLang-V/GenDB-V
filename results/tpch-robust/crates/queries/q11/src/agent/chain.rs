//! The path for run lists that are already in key order from range to range (`chain_ok`): every list has strictly
//! increasing keys and each non-empty list ends at or below the first key of the next non-empty list. Then the only
//! repeated keys are a group that continues from one range into the next: `fix_boundaries` moves such a last entry
//! into the next non-empty list's first entry (a carry, also across empty lists and across lists of one entry), so
//! that the concatenated lists have strictly increasing keys; `ListFilter` (one task per list) keeps the entries
//! above the HAVING threshold in place and sorts them by sum, descending.
//!
//! Proof of `fix_boundaries`: the processed lists followed by the carry are, as one sequence, the input lists'
//! entries with the carried sums merged: the same sums and keys per key, no larger absolute mass, strictly
//! increasing keys; a pending carry has the first key of the next non-empty list, and without a carry that key is
//! above the sequence's last key (`nfh`, `nfk`: the next non-empty list and its first key).
use vstd::prelude::*;
use crate::spec::numeric::abs;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask, fork_join};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::groups::*;
use crate::agent::runs::*;
use crate::agent::scan::imax;
use crate::agent::common::msort::{pairs, desc, sort_range, lemma_pairs_split, lemma_pairs_frame, lemma_pairs_push};
use crate::agent::filter::{Sorted, ms_all, lemma_ms_all_push};
use crate::agent::kmerge::{cat_views, all_strict, lemma_cat_views_prefix};

verus! {

broadcast use vstd::multiset::group_multiset_axioms, vstd::seq_lib::group_to_multiset_ensures;

/// Some list at index `t` or later is non-empty.
pub open spec fn nfh(ls: Seq<Sorted>, t: int) -> bool
    decreases ls.len() - t,
{
    if t < 0 || t >= ls.len() { false } else if ls[t].n > 0 { true } else { nfh(ls, t + 1) }
}

/// The first key of the first non-empty list at index `t` or later.
pub open spec fn nfk(ls: Seq<Sorted>, t: int) -> int
    decreases ls.len() - t,
{
    if t < 0 || t >= ls.len() { 0 } else if ls[t].n > 0 { ls[t].k@[0] as int } else { nfk(ls, t + 1) }
}

/// The lists are chained: strictly increasing keys, and each non-empty list ends at or below the first key of the
/// next non-empty list.
pub open spec fn chain_ok(ls: Seq<Sorted>) -> bool {
    &&& all_strict(ls)
    &&& forall|t: int| 0 <= t < ls.len() && (#[trigger] ls[t]).n > 0 && nfh(ls, t + 1)
        ==> ls[t].k@[ls[t].n - 1] as int <= nfk(ls, t + 1)
}

/// The next non-empty list after each list, and its first key (computed backwards).
fn next_firsts(ls: &Vec<Sorted>) -> (r: (Vec<bool>, Vec<i64>))
    requires forall|t: int| 0 <= t < ls@.len() ==> (#[trigger] ls@[t]).wf(),
    ensures
        r.0@.len() == ls@.len(), r.1@.len() == ls@.len(),
        forall|t: int| 0 <= t < ls@.len() ==> #[trigger] r.0@[t] == nfh(ls@, t + 1) && r.1@[t] as int == nfk(ls@, t + 1),
{
    let nl = ls.len();
    let mut h: Vec<bool> = vec![false; nl];
    let mut k: Vec<i64> = vec![0i64; nl];
    let mut have = false;
    let mut key: i64 = 0;
    let mut t: usize = nl;
    while t > 0
        invariant
            t <= nl, nl == ls@.len(), h@.len() == nl, k@.len() == nl,
            forall|u: int| 0 <= u < ls@.len() ==> (#[trigger] ls@[u]).wf(),
            have == nfh(ls@, t as int), have ==> key as int == nfk(ls@, t as int),
            forall|u: int| t <= u < nl ==> #[trigger] h@[u] == nfh(ls@, u + 1) && k@[u] as int == nfk(ls@, u + 1),
        decreases t,
    {
        t = t - 1;
        let ghost h0 = h@;
        let ghost k0 = k@;
        h.set(t, have);
        k.set(t, if have { key } else { 0 });
        proof {
            if !have {
                assert(nfk(ls@, t + 1) == 0) by { lemma_nfk_none(ls@, t + 1); }
            }
            assert forall|u: int| t <= u < nl implies #[trigger] h@[u] == nfh(ls@, u + 1) && k@[u] as int == nfk(ls@, u + 1) by {
                if u > t { assert(h@[u] == h0[u] && k@[u] == k0[u]); }
            }
        }
        let l = &ls[t];
        if l.n > 0 {
            proof { assert(l.n <= l.k@.len()); }
            have = true;
            key = l.k[0];
        }
    }
    (h, k)
}

/// Without a non-empty list from `t`, `nfk` is 0.
proof fn lemma_nfk_none(ls: Seq<Sorted>, t: int)
    requires !nfh(ls, t),
    ensures nfk(ls, t) == 0,
    decreases ls.len() - t,
{
    if 0 <= t < ls.len() {
        lemma_nfk_none(ls, t + 1);
    }
}

/// Whether the lists are chained (`sorted[t]`: list `t` has strictly increasing keys).
pub fn is_chained(ls: &Vec<Sorted>, sorted: &Vec<bool>) -> (r: bool)
    requires
        sorted@.len() == ls@.len(),
        forall|t: int| 0 <= t < ls@.len() ==> (#[trigger] ls@[t]).wf() && (sorted@[t] ==> strict(ls@[t].view())),
    ensures r ==> chain_ok(ls@),
{
    let nl = ls.len();
    let (nh, nk) = next_firsts(ls);
    let mut t: usize = 0;
    while t < nl
        invariant
            nl == ls@.len(), sorted@.len() == nl, t <= nl, nh@.len() == nl, nk@.len() == nl,
            forall|u: int| 0 <= u < ls@.len() ==> (#[trigger] ls@[u]).wf() && (sorted@[u] ==> strict(ls@[u].view())),
            forall|u: int| 0 <= u < nl ==> #[trigger] nh@[u] == nfh(ls@, u + 1) && nk@[u] as int == nfk(ls@, u + 1),
            forall|u: int| 0 <= u < t ==> #[trigger] sorted@[u],
            forall|u: int| 0 <= u < t && (#[trigger] ls@[u]).n > 0 && nfh(ls@, u + 1)
                ==> ls@[u].k@[ls@[u].n - 1] as int <= nfk(ls@, u + 1),
        decreases nl - t,
    {
        if !sorted[t] {
            return false;
        }
        let l = &ls[t];
        if l.n > 0 && nh[t] {
            proof { assert(l.n <= l.k@.len()); }
            if l.k[l.n - 1] > nk[t] {
                return false;
            }
        }
        t = t + 1;
    }
    proof {
        assert forall|u: int| 0 <= u < ls@.len() implies (#[trigger] ls@[u]).wf() && strict(ls@[u].view()) by {
            assert(sorted@[u]);
        }
    }
    true
}

/// The carry as a sequence of at most one entry.
pub open spec fn carry_seq(carry: bool, cs: i128, ck: i64) -> Seq<(int, int)> {
    if carry { seq![(cs as int, ck as int)] } else { Seq::empty() }
}

/// Move each list's last entry into the next non-empty list's first entry when their keys are equal. The result
/// has strictly increasing keys from list to list, the same sums and keys, at most the same absolute mass.
pub fn fix_boundaries(lists: Vec<Sorted>) -> (r: Vec<Sorted>)
    requires
        chain_ok(lists@),
        rs_abs(cat_views(lists@, lists@.len() as int)) <= imax(),
    ensures
        r@.len() == lists@.len(),
        forall|t: int| 0 <= t < r@.len() ==> (#[trigger] r@[t]).wf() && r@[t].v@.len() == lists@[t].v@.len(),
        strict(cat_views(r@, r@.len() as int)),
        same_runs(cat_views(r@, r@.len() as int), cat_views(lists@, lists@.len() as int)),
        cat_views(r@, r@.len() as int).len() <= cat_views(lists@, lists@.len() as int).len(),
{
    let nl = lists.len();
    let ghost ls = lists@;
    let (nh, nk) = next_firsts(&lists);
    let mut lists = lists;
    let mut out: Vec<Sorted> = Vec::new();
    let mut carry = false;
    let mut ck: i64 = 0;
    let mut cs: i128 = 0;
    let mut t: usize = 0;
    proof {
        assert(cat_views(out@, 0) =~= Seq::<(int, int)>::empty());
        assert(cat_views(ls, 0) =~= Seq::<(int, int)>::empty());
    }
    while t < nl
        invariant
            t <= nl, nl == ls.len(), lists@.len() == nl - t, out@.len() == t,
            nh@.len() == nl, nk@.len() == nl, chain_ok(ls), rs_abs(cat_views(ls, nl as int)) <= imax(),
            forall|u: int| 0 <= u < nl ==> #[trigger] nh@[u] == nfh(ls, u + 1) && nk@[u] as int == nfk(ls, u + 1),
            forall|i: int| 0 <= i < nl - t ==> #[trigger] lists@[i] == ls[i + t],
            forall|i: int| 0 <= i < t ==> (#[trigger] out@[i]).wf() && out@[i].v@.len() == ls[i].v@.len(),
            ({
                let o = cat_views(out@, t as int) + carry_seq(carry, cs, ck);
                let c = cat_views(ls, t as int);
                &&& same_runs(o, c) && o.len() <= c.len()
                &&& strict(o)
                &&& o.len() == 0 ==> !carry
                &&& o.len() > 0 && carry ==> nfh(ls, t as int) && nfk(ls, t as int) == ck && o.last().1 == ck
                &&& o.len() > 0 && !carry && nfh(ls, t as int) ==> nfk(ls, t as int) > o.last().1
            }),
        decreases nl - t,
    {
        let ghost lb = lists@;
        let mut l = lists.remove(0);
        let ghost l0 = l;
        let ghost o = cat_views(out@, t as int) + carry_seq(carry, cs, ck);
        let ghost a = cat_views(out@, t as int);
        let ghost c = cat_views(ls, t as int);
        let ghost lv = l0.view();
        proof {
            assert(l == ls[t as int]) by { assert(lb[0] == ls[0 + t]); }
            assert forall|i: int| 0 <= i < nl - (t + 1) implies #[trigger] lists@[i] == ls[i + (t + 1)] by {
                assert(lists@[i] == lb[i + 1]);
                assert(lb[i + 1] == ls[(i + 1) + t]);
            }
            assert(l.wf() && strict(lv));
            lemma_abs_concat(c, lv);
            lemma_abs_nonneg(lv);
            lemma_cat_abs_mono(ls, t + 1, nl as int);
            assert(cat_views(ls, t + 1) == c + lv);
        }
        if l.n > 0 {
            proof {
                // this list is the next non-empty one: its first key is nfk(ls, t)
                assert(nfh(ls, t as int) && nfk(ls, t as int) == l.k@[0] as int);
                assert(lv[0] == (l.v@[0] as int, l.k@[0] as int));
            }
            if carry {
                let s0 = l.v[0];
                let ghost e = (cs as int, ck as int);
                proof {
                    assert(o == a.push(e));
                    lemma_abs_push(a, e);
                    lemma_abs_entry(lv, 0);
                    lemma_abs_nonneg(a);
                    assert(abs(cs as int) + abs(s0 as int) <= rs_abs(o) + rs_abs(lv));
                }
                l.v.set(0, s0 + cs);
                carry = false;
                proof {
                    let lv2 = l.view();
                    assert(lv2 =~= lv.update(0, (cs + s0, lv[0].1)));
                    lemma_merge_first(a, e, lv, lv2);
                    lemma_abs_concat(o, lv);
                    // strict: the keys of `a` are below the carry's key, the list's first key
                    assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < lv2.len() implies (#[trigger] a[i]).1 < (#[trigger] lv2[j]).1 by {
                        assert(o[i] == a[i]);
                        assert(o[o.len() - 1] == e);
                        assert(o[i].1 < o[o.len() - 1].1);
                        if j > 0 { assert(lv[0].1 < lv[j].1); assert(lv2[j] == lv[j]); }
                    }
                    assert(strict(lv2)) by {
                        assert forall|i: int, j: int| 0 <= i < j < lv2.len() implies (#[trigger] lv2[i]).1 < (#[trigger] lv2[j]).1 by {
                            assert(lv[i].1 < lv[j].1);
                        }
                    }
                    assert(strict(a)) by {
                        assert forall|i: int, j: int| 0 <= i < j < a.len() implies (#[trigger] a[i]).1 < (#[trigger] a[j]).1 by {
                            assert(o[i] == a[i] && o[j] == a[j]);
                        }
                    }
                    lemma_strict_concat(a, lv2);
                    lemma_rs_concat_all(o, lv);
                    lemma_rs_concat_all(c, lv);
                }
            } else {
                proof {
                    assert(o == a);
                    assert forall|i: int, j: int| 0 <= i < o.len() && 0 <= j < lv.len() implies (#[trigger] o[i]).1 < (#[trigger] lv[j]).1 by {
                        assert(o.last() == o[o.len() - 1]);
                        if i < o.len() - 1 { assert(o[i].1 < o[o.len() - 1].1); }
                        if j > 0 { assert(lv[0].1 < lv[j].1); }
                    }
                    lemma_strict_concat(o, lv);
                    lemma_rs_concat_all(o, lv);
                    lemma_rs_concat_all(c, lv);
                    lemma_abs_concat(o, lv);
                }
            }
            let ghost sq = a + l.view();
            proof {
                assert(same_runs(sq, c + lv));
                assert(sq.len() <= (c + lv).len());
                assert(strict(sq));
                assert(sq.last().1 == lv.last().1) by {
                    assert(sq[sq.len() - 1] == l.view()[l.view().len() - 1]);
                    assert(l.view()[l.view().len() - 1].1 == lv[lv.len() - 1].1);
                }
            }
            // carry this list's last entry to the next non-empty list when it continues the group
            let ln = l.n;
            proof { assert(ln <= l.k@.len()); }
            if nh[t] && nk[t] == l.k[ln - 1] {
                carry = true;
                ck = l.k[ln - 1];
                cs = l.v[ln - 1];
                let ghost lfull = l.view();
                l.n = ln - 1;
                proof {
                    lemma_pairs_push(l.v@, l.k@, 0, (ln - 1) as int);
                    assert(l.view().push((cs as int, ck as int)) == lfull);
                    assert(a + l.view() + carry_seq(carry, cs, ck) =~= sq);
                }
            } else {
                proof {
                    assert(a + l.view() + carry_seq(carry, cs, ck) =~= sq);
                    if nfh(ls, t + 1) {
                        assert(ls[t as int].k@[ls[t as int].n - 1] as int <= nfk(ls, t + 1));
                    }
                }
            }
            let ghost out0 = out@;
            out.push(l);
            proof {
                lemma_cat_views_prefix(out@, out0, t as int);
                assert(cat_views(out@, t + 1) == a + out@[t as int].view());
                assert(out@[t as int] == l);
                assert forall|i: int| 0 <= i < t + 1 implies (#[trigger] out@[i]).wf() && out@[i].v@.len() == ls[i].v@.len() by {
                    if i < t { assert(out@[i] == out0[i]); }
                }
            }
        } else {
            proof {
                assert(lv =~= Seq::<(int, int)>::empty());
                assert(nfh(ls, t as int) == nfh(ls, t + 1));
                assert(nfk(ls, t as int) == nfk(ls, t + 1));
                assert(c + lv =~= c);
            }
            let ghost out0 = out@;
            out.push(l);
            proof {
                lemma_cat_views_prefix(out@, out0, t as int);
                assert(cat_views(out@, t + 1) == a + out@[t as int].view());
                assert(out@[t as int] == l);
                assert(a + l.view() =~= a);
                assert forall|i: int| 0 <= i < t + 1 implies (#[trigger] out@[i]).wf() && out@[i].v@.len() == ls[i].v@.len() by {
                    if i < t { assert(out@[i] == out0[i]); }
                }
            }
        }
        t = t + 1;
    }
    proof {
        assert(!nfh(ls, nl as int));
        assert(carry_seq(carry, cs, ck) =~= Seq::<(int, int)>::empty());
        assert(cat_views(out@, nl as int) + carry_seq(carry, cs, ck) =~= cat_views(out@, nl as int));
    }
    out
}

/// Merging carry `e` into the first entry of `lv` (giving `lv2`) keeps sums and keys of `a + [e] + lv`.
proof fn lemma_merge_first(a: Seq<(int, int)>, e: (int, int), lv: Seq<(int, int)>, lv2: Seq<(int, int)>)
    requires lv.len() > 0, lv[0].1 == e.1, lv2 == lv.update(0, (e.0 + lv[0].0, lv[0].1)),
    ensures
        forall|key: int| #[trigger] rs_sum(a + lv2, key) == rs_sum(a.push(e) + lv, key),
        forall|key: int| #[trigger] rs_has(a + lv2, key) == rs_has(a.push(e) + lv, key),
        rs_abs(a + lv2) <= rs_abs(a.push(e) + lv),
{
    let rest = lv.drop_first();
    assert(lv =~= seq![lv[0]] + rest);
    assert(lv2 =~= seq![(e.0 + lv[0].0, lv[0].1)] + rest);
    assert forall|key: int| #[trigger] rs_sum(a + lv2, key) == rs_sum(a.push(e) + lv, key) by {
        lemma_rs_concat(a, lv2, key);
        lemma_rs_concat(a.push(e), lv, key);
        lemma_rs_push(a, e, key);
        lemma_rs_concat(seq![lv[0]], rest, key);
        lemma_rs_concat(seq![(e.0 + lv[0].0, lv[0].1)], rest, key);
        lemma_rs_push(Seq::<(int, int)>::empty(), lv[0], key);
        lemma_rs_push(Seq::<(int, int)>::empty(), (e.0 + lv[0].0, lv[0].1), key);
        assert(Seq::<(int, int)>::empty().push(lv[0]) =~= seq![lv[0]]);
        assert(Seq::<(int, int)>::empty().push((e.0 + lv[0].0, lv[0].1)) =~= seq![(e.0 + lv[0].0, lv[0].1)]);
    }
    assert forall|key: int| #[trigger] rs_has(a + lv2, key) == rs_has(a.push(e) + lv, key) by {
        lemma_rs_concat(a, lv2, key);
        lemma_rs_concat(a.push(e), lv, key);
        lemma_rs_push(a, e, key);
        lemma_rs_concat(seq![lv[0]], rest, key);
        lemma_rs_concat(seq![(e.0 + lv[0].0, lv[0].1)], rest, key);
        lemma_rs_push(Seq::<(int, int)>::empty(), lv[0], key);
        lemma_rs_push(Seq::<(int, int)>::empty(), (e.0 + lv[0].0, lv[0].1), key);
        assert(Seq::<(int, int)>::empty().push(lv[0]) =~= seq![lv[0]]);
        assert(Seq::<(int, int)>::empty().push((e.0 + lv[0].0, lv[0].1)) =~= seq![(e.0 + lv[0].0, lv[0].1)]);
    }
    lemma_abs_concat(a, lv2);
    lemma_abs_concat(a.push(e), lv);
    lemma_abs_push(a, e);
    lemma_abs_concat(seq![lv[0]], rest);
    lemma_abs_concat(seq![(e.0 + lv[0].0, lv[0].1)], rest);
    lemma_abs_push(Seq::<(int, int)>::empty(), lv[0]);
    lemma_abs_push(Seq::<(int, int)>::empty(), (e.0 + lv[0].0, lv[0].1));
    assert(Seq::<(int, int)>::empty().push(lv[0]) =~= seq![lv[0]]);
    assert(Seq::<(int, int)>::empty().push((e.0 + lv[0].0, lv[0].1)) =~= seq![(e.0 + lv[0].0, lv[0].1)]);
}

/// Sums of a concatenation (all keys).
proof fn lemma_rs_concat_all(a: Seq<(int, int)>, b: Seq<(int, int)>)
    ensures
        forall|key: int| #[trigger] rs_sum(a + b, key) == rs_sum(a, key) + rs_sum(b, key),
        forall|key: int| #[trigger] rs_has(a + b, key) == (rs_has(a, key) || rs_has(b, key)),
{
    assert forall|key: int| #[trigger] rs_sum(a + b, key) == rs_sum(a, key) + rs_sum(b, key) by {
        lemma_rs_concat(a, b, key);
    }
    assert forall|key: int| #[trigger] rs_has(a + b, key) == (rs_has(a, key) || rs_has(b, key)) by {
        lemma_rs_concat(a, b, key);
    }
}

/// The concatenation of more lists has at least the mass.
proof fn lemma_cat_abs_mono(ls: Seq<Sorted>, t: int, n: int)
    requires 0 <= t <= n,
    ensures rs_abs(cat_views(ls, t)) <= rs_abs(cat_views(ls, n)),
    decreases n - t,
{
    if n > t {
        lemma_cat_abs_mono(ls, t, n - 1);
        lemma_abs_concat(cat_views(ls, n - 1), ls[n - 1].view());
        lemma_abs_nonneg(ls[n - 1].view());
    }
}

/// Keep the entries of one list whose sum exceeds `thr`, sorted by sum, descending (the task allocates the sort's
/// scratch for the kept entries).
pub struct ListFilter {
    pub list: Sorted,
    pub thr: i128,
}

impl WorkerTask for ListFilter {
    type Output = Sorted;

    open spec fn pre(&self) -> bool {
        self.list.wf()
    }

    open spec fn post(&self, out: Sorted) -> bool {
        &&& out.wf() && desc(out.view())
        &&& out.view().to_multiset() == above(self.list.view(), self.thr as int).to_multiset()
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.list.n as u64)
    }

    fn run(self) -> (out: Sorted) {
        let ListFilter { list, thr } = self;
        let Sorted { v, k, n } = list;
        let mut v = v;
        let mut k = k;
        let f = keep_above(&mut v, &mut k, n, thr);
        let ghost passing = pairs(v@, k@, 0, f as int);
        // only the kept entries stay; the sort's scratch has their length
        v.truncate(f);
        k.truncate(f);
        proof {
            assert(pairs(v@, k@, 0, f as int) =~= passing);
        }
        let mut bv: Vec<i128> = vec![0i128; f];
        let mut bk: Vec<i64> = vec![0i64; f];
        sort_range(&mut v, &mut k, &mut bv, &mut bk, 0, f);
        Sorted { v, k, n: f }
    }
}

/// The filtered lists hold the passing entries of the first `t` lists.
proof fn lemma_ms_filtered(outs: Seq<Sorted>, ls: Seq<Sorted>, thr: int, t: int)
    requires
        0 <= t <= outs.len(), outs.len() == ls.len(),
        forall|i: int| 0 <= i < outs.len() ==> (#[trigger] outs[i]).view().to_multiset() == above(ls[i].view(), thr).to_multiset(),
    ensures ms_all(outs.take(t)) == above(cat_views(ls, t), thr).to_multiset(),
    decreases t,
{
    if t == 0 {
        assert(outs.take(0) =~= Seq::<Sorted>::empty());
        assert(cat_views(ls, 0) =~= Seq::<(int, int)>::empty());
        assert(above(cat_views(ls, 0), thr) =~= Seq::<(int, int)>::empty());
        assert(above(cat_views(ls, 0), thr).to_multiset() =~= vstd::multiset::Multiset::<(int, int)>::empty());
    } else {
        lemma_ms_filtered(outs, ls, thr, t - 1);
        assert(outs.take(t).drop_last() =~= outs.take(t - 1));
        assert(outs.take(t).last() == outs[t - 1]);
        lemma_above_concat(cat_views(ls, t - 1), ls[t - 1].view(), thr);
        vstd::seq_lib::lemma_multiset_commutative(above(cat_views(ls, t - 1), thr), above(ls[t - 1].view(), thr));
    }
}

/// Filter every list (one task per list; on the calling thread when there are fewer than `part::PAR_RUNS` runs):
/// the passing entries sorted by sum.
pub fn filter_lists(lists: Vec<Sorted>, thr: i128, total: usize, dispatch: &mut Dispatch)
    -> (r: Result<Vec<Sorted>, WorkerFailure>)
    requires
        1 <= lists@.len() <= MAX_WORKERS,
        forall|t: int| 0 <= t < lists@.len() ==> (#[trigger] lists@[t]).wf(),
    ensures
        r matches Ok(outs) ==> {
            &&& outs@.len() == lists@.len()
            &&& forall|i: int| 0 <= i < outs@.len() ==> (#[trigger] outs@[i]).wf() && desc(outs@[i].view())
            &&& ms_all(outs@) == above(cat_views(lists@, lists@.len() as int), thr as int).to_multiset()
        },
{
    let nl = lists.len();
    let ghost ls = lists@;
    let mut lists = lists;
    let mut tasks: Vec<ListFilter> = Vec::new();
    let mut t: usize = 0;
    while t < nl
        invariant
            t <= nl, nl == ls.len(), lists@.len() == nl - t, tasks@.len() == t,
            forall|i: int| 0 <= i < nl - t ==> #[trigger] lists@[i] == ls[i + t],
            forall|i: int| 0 <= i < ls.len() ==> (#[trigger] ls[i]).wf(),
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre() && tasks@[i].list == ls[i] && tasks@[i].thr == thr,
        decreases nl - t,
    {
        let ghost lb = lists@;
        let l = lists.remove(0);
        proof {
            assert(l == ls[t as int]) by { assert(lb[0] == ls[0 + t]); }
            assert forall|i: int| 0 <= i < nl - (t + 1) implies #[trigger] lists@[i] == ls[i + (t + 1)] by {
                assert(lists@[i] == lb[i + 1]);
                assert(lb[i + 1] == ls[(i + 1) + t]);
            }
        }
        let task = ListFilter { list: l, thr };
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            assert forall|i: int| 0 <= i < t + 1 implies (#[trigger] tasks@[i]).pre() && tasks@[i].list == ls[i] && tasks@[i].thr == thr by {
                if i < t { assert(tasks@[i] == t0[i]); }
            }
        }
        t = t + 1;
    }
    let ghost tg = tasks@;
    let outs = if nl == 1 || total < crate::agent::part::PAR_RUNS {
        let mut tasks = tasks;
        let mut v: Vec<Sorted> = Vec::new();
        let mut t: usize = 0;
        while t < nl
            invariant
                t <= nl, tasks@.len() == nl - t, v@.len() == t, tg.len() == nl,
                forall|i: int| 0 <= i < nl - t ==> #[trigger] tasks@[i] == tg[i + t],
                forall|i: int| 0 <= i < t ==> tg[i].post(#[trigger] v@[i]),
                forall|i: int| 0 <= i < nl ==> (#[trigger] tg[i]).pre(),
            decreases nl - t,
        {
            let ghost tb = tasks@;
            let task = tasks.remove(0);
            proof {
                assert(task == tg[t as int]) by { assert(tb[0] == tg[0 + t]); }
                assert forall|i: int| 0 <= i < nl - (t + 1) implies #[trigger] tasks@[i] == tg[i + (t + 1)] by {
                    assert(tasks@[i] == tb[i + 1]);
                    assert(tb[i + 1] == tg[(i + 1) + t]);
                }
            }
            let o = task.run();
            let ghost v0 = v@;
            v.push(o);
            proof {
                assert forall|i: int| 0 <= i < t + 1 implies tg[i].post(#[trigger] v@[i]) by {
                    if i < t { assert(v@[i] == v0[i]); }
                }
            }
            t = t + 1;
        }
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(e) => return Err(e),
        }
    };
    proof {
        assert forall|i: int| 0 <= i < nl implies (#[trigger] outs@[i]).view().to_multiset() == above(ls[i].view(), thr as int).to_multiset()
            && outs@[i].wf() && desc(outs@[i].view()) by {
            assert(tg[i].post(outs@[i]));
        }
        lemma_ms_filtered(outs@, ls, thr as int, nl as int);
        assert(outs@.take(nl as int) =~= outs@);
    }
    Ok(outs)
}

} // verus!
