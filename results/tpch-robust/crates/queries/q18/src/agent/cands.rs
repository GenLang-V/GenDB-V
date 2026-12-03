//! Output candidates: a candidate is a qualifying order (`ord_ok`) with its quantity sum and ORDER BY values
//! (`cand_ok`). Every worker task of the second stage owns a set of orders rows and returns the candidates of its
//! qualifying rows, once each (`block_ok`), with a top-100 selection of them; the blocks of all tasks together are
//! the qualifying orders, once each (`blocks_ok`).
use vstd::prelude::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::agent::tables::*;
use crate::agent::groups::*;
use crate::agent::topk::*;

verus! {

/// Candidate `x` is qualifying orders row `x.o` with its sum and ORDER BY values.
pub open spec fn cand_ok(x: Cand, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& (x.o as int) < n_o(sv)
    &&& x.sum as int == order_sum(sv, x.o as int)
    &&& x.price == otp(sv)[x.o as int] && x.date == od(sv)[x.o as int]
    &&& ord_ok(sv, ps, x.o as int)
}

/// `seen` lists, once each, the candidates of the qualifying orders rows `j` that task `t` owns (`owner(j) == t`).
pub open spec fn block_ok(seen: Seq<Cand>, sv: StoresView, ps: Seq<Literal>, owner: spec_fn(int) -> int, t: int) -> bool {
    &&& forall|u: int| 0 <= u < seen.len() ==> cand_ok(#[trigger] seen[u], sv, ps) && owner(seen[u].o as int) == t
    &&& forall|u: int, w: int| 0 <= u < w < seen.len() ==> #[trigger] seen[u].o != #[trigger] seen[w].o
    &&& forall|j: int| 0 <= j < n_o(sv) && #[trigger] ord_ok(sv, ps, j) && owner(j) == t ==>
            exists|u: int| 0 <= u < seen.len() && seen[u].o == j
}

/// `all` lists, once each, the candidates of all qualifying orders rows.
pub open spec fn blocks_ok(all: Seq<Cand>, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& forall|u: int| 0 <= u < all.len() ==> cand_ok(#[trigger] all[u], sv, ps)
    &&& forall|u: int, w: int| 0 <= u < w < all.len() ==> #[trigger] all[u].o != #[trigger] all[w].o
    &&& forall|j: int| 0 <= j < n_o(sv) && #[trigger] ord_ok(sv, ps, j) ==> exists|u: int| 0 <= u < all.len() && all[u].o == j
}

/// The result of a second stage: one top-100 selection per task, of the task's block of candidates (ghost), and the
/// owner of every orders row (one of the tasks).
pub struct StageRes {
    pub tops: Vec<Vec<Cand>>,
    pub seens: Ghost<Seq<Seq<Cand>>>,
    pub owner: Ghost<spec_fn(int) -> int>,
}

pub open spec fn stage_res_ok(r: StageRes, sv: StoresView, ps: Seq<Literal>) -> bool {
    let nt = r.tops@.len() as int;
    &&& r.seens@.len() == nt
    &&& forall|t: int| 0 <= t < nt ==> topk_of(#[trigger] r.seens@[t], r.tops@[t]@) && block_ok(r.seens@[t], sv, ps, r.owner@, t)
    &&& forall|j: int| 0 <= j < n_o(sv) ==> 0 <= #[trigger] (r.owner@)(j) < nt
}

/// The candidates of the blocks of owners `0..t` (`owner(j)` is the task owning row `j`).
pub open spec fn owned_upto(all: Seq<Cand>, sv: StoresView, ps: Seq<Literal>, owner: spec_fn(int) -> int, t: int) -> bool {
    &&& forall|u: int| 0 <= u < all.len() ==> cand_ok(#[trigger] all[u], sv, ps) && 0 <= owner(all[u].o as int) < t
    &&& forall|u: int, w: int| 0 <= u < w < all.len() ==> #[trigger] all[u].o != #[trigger] all[w].o
    &&& forall|j: int| 0 <= j < n_o(sv) && #[trigger] ord_ok(sv, ps, j) && 0 <= owner(j) < t ==>
            exists|u: int| 0 <= u < all.len() && all[u].o == j
}

/// Appending the block of owner `t` to the candidates of owners `0..t`: the candidates of owners `0..t + 1`; the
/// two are disjoint.
pub proof fn lemma_owned_append(all: Seq<Cand>, b: Seq<Cand>, sv: StoresView, ps: Seq<Literal>, owner: spec_fn(int) -> int, t: int)
    requires owned_upto(all, sv, ps, owner, t), block_ok(b, sv, ps, owner, t), 0 <= t,
    ensures
        owned_upto(all + b, sv, ps, owner, t + 1),
        forall|x: Cand| all.contains(x) ==> !b.contains(x),
{
    let ab = all + b;
    assert forall|u: int| 0 <= u < ab.len() implies cand_ok(#[trigger] ab[u], sv, ps) && 0 <= owner(ab[u].o as int) < t + 1 by {
        if u >= all.len() {
            assert(ab[u] == b[u - all.len()]);
            assert(cand_ok(b[u - all.len()], sv, ps));
        }
    }
    assert forall|u: int, w: int| 0 <= u < w < ab.len() implies #[trigger] ab[u].o != #[trigger] ab[w].o by {
        if w < all.len() {
        } else if u >= all.len() {
            assert(ab[u] == b[u - all.len()] && ab[w] == b[w - all.len()]);
        } else {
            assert(ab[w] == b[w - all.len()]);
            assert(owner(ab[w].o as int) == t);
            assert(owner(ab[u].o as int) < t);
        }
    }
    assert forall|j: int| 0 <= j < n_o(sv) && #[trigger] ord_ok(sv, ps, j) && 0 <= owner(j) < t + 1 implies
        exists|u: int| 0 <= u < ab.len() && ab[u].o == j by {
        if owner(j) < t {
            let u = choose|u: int| 0 <= u < all.len() && all[u].o == j;
            assert(ab[u] == all[u]);
        } else {
            let u = choose|u: int| 0 <= u < b.len() && b[u].o == j;
            assert(ab[all.len() + u] == b[u]);
        }
    }
    assert forall|x: Cand| all.contains(x) implies !b.contains(x) by {
        if b.contains(x) {
            let u = choose|u: int| 0 <= u < all.len() && all[u] == x;
            let w = choose|w: int| 0 <= w < b.len() && b[w] == x;
            assert(owner(all[u].o as int) < t);
            assert(owner(b[w].o as int) == t);
        }
    }
}

/// The candidates of every owner of the rows are all candidates.
pub proof fn lemma_owned_all(all: Seq<Cand>, sv: StoresView, ps: Seq<Literal>, owner: spec_fn(int) -> int, t: int)
    requires owned_upto(all, sv, ps, owner, t), forall|j: int| 0 <= j < n_o(sv) ==> 0 <= #[trigger] owner(j) < t,
    ensures blocks_ok(all, sv, ps),
{
}

} // verus!
