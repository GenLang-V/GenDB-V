//! Helpers for conditions above a LEFT JOIN: a WHERE conjunct over the left side alone (`column_references::pshort`)
//! is decided on the left row (`column_references::lemma_pred_prefix`); the left-nested conjunction of a list of
//! conjuncts (`and_all_left`) whose flattening is the list; and laws of `keep` and `flat_by` (block concatenations) used to state a
//! filtered LEFT JOIN per left row.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::relations::inputs_and_tuples::and_conjs;
use crate::link::join::keep;
use crate::engine_link::bag::flat_by;

verus! {

// ------------------------------------------------------------------------------------------- short conditions

// ------------------------------------------------------------------------------------------- conjunctions

/// The conjunction of a non-empty list of conditions, left-deep.
pub open spec fn and_all_left(cs: Seq<Pred>) -> Pred
    decreases cs.len(),
{
    if cs.len() <= 1 {
        cs[0]
    } else {
        Pred::And(Box::new(and_all_left(cs.drop_last())), Box::new(cs.last()))
    }
}

pub proof fn lemma_and_all_left(cs: Seq<Pred>)
    requires
        cs.len() >= 1,
        forall|k: int| 0 <= k < cs.len() ==> !(#[trigger] cs[k] is And),
    ensures
        and_conjs(and_all_left(cs)) == cs,
    decreases cs.len(),
{
    if cs.len() == 1 {
        assert(and_conjs(cs[0]) == seq![cs[0]]);
        assert(seq![cs[0]] =~= cs);
    } else {
        let d = cs.drop_last();
        assert forall|k: int| 0 <= k < d.len() implies !(#[trigger] d[k] is And) by {
            assert(d[k] == cs[k]);
        }
        lemma_and_all_left(d);
        assert(!(cs[cs.len() - 1] is And));
        assert(and_conjs(cs.last()) == seq![cs.last()]);
        assert(d + seq![cs.last()] =~= cs);
    }
}

// ------------------------------------------------------------------------------------------- keep / flat_by

pub proof fn lemma_keep_empty(s: Seq<Row>, f: spec_fn(Row) -> bool)
    ensures (keep(s, f).len() == 0) == (forall|j: int| 0 <= j < s.len() ==> !f(#[trigger] s[j])),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        lemma_keep_empty(d, f);
        if forall|j: int| 0 <= j < s.len() ==> !f(#[trigger] s[j]) {
            assert forall|j: int| 0 <= j < d.len() implies !f(#[trigger] d[j]) by {
                assert(d[j] == s[j]);
            }
            assert(!f(s[s.len() - 1]));
        }
        if keep(s, f).len() == 0 {
            assert(!f(s.last()));
            assert forall|j: int| 0 <= j < s.len() implies !f(#[trigger] s[j]) by {
                if j < d.len() {
                    assert(d[j] == s[j]);
                }
            }
        }
    }
}

pub proof fn lemma_keep_elem(s: Seq<Row>, f: spec_fn(Row) -> bool, k: int) -> (j: int)
    requires 0 <= k < keep(s, f).len(),
    ensures 0 <= j < s.len(), keep(s, f)[k] == s[j], f(s[j]),
    decreases s.len(),
{
    let d = s.drop_last();
    if f(s.last()) && k == keep(d, f).len() {
        (s.len() - 1) as int
    } else {
        let j = lemma_keep_elem(d, f, k);
        assert(d[j] == s[j]);
        j
    }
}

pub proof fn lemma_keep_all(s: Seq<Row>, f: spec_fn(Row) -> bool)
    requires forall|j: int| 0 <= j < s.len() ==> f(#[trigger] s[j]),
    ensures keep(s, f) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|j: int| 0 <= j < d.len() implies f(#[trigger] d[j]) by {
            assert(d[j] == s[j]);
        }
        lemma_keep_all(d, f);
        assert(f(s[s.len() - 1]));
        assert(d.push(s.last()) =~= s);
    }
}

pub proof fn lemma_flat_by_elem<A>(s: Seq<A>, g: spec_fn(A) -> Seq<Row>, q: int) -> (ik: (int, int))
    requires 0 <= q < flat_by(s, g).len(),
    ensures 0 <= ik.0 < s.len(), 0 <= ik.1 < g(s[ik.0]).len(), flat_by(s, g)[q] == g(s[ik.0])[ik.1],
    decreases s.len(),
{
    let d = s.drop_last();
    let a = flat_by(d, g);
    if q < a.len() {
        let (i, k) = lemma_flat_by_elem(d, g, q);
        assert(d[i] == s[i]);
        (i, k)
    } else {
        ((s.len() - 1) as int, q - a.len())
    }
}

/// The empty-or-`h` block of a row under a filter.
pub open spec fn guard_block(f: spec_fn(Row) -> bool, h: spec_fn(Row) -> Seq<Row>) -> spec_fn(Row) -> Seq<Row> {
    |l: Row| if f(l) { h(l) } else { Seq::<Row>::empty() }
}

pub proof fn lemma_flat_guard(s: Seq<Row>, f: spec_fn(Row) -> bool, h: spec_fn(Row) -> Seq<Row>)
    ensures flat_by(s, guard_block(f, h)) == flat_by(keep(s, f), h),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        lemma_flat_guard(d, f, h);
        let k = keep(d, f);
        if f(s.last()) {
            assert(k.push(s.last()).drop_last() =~= k);
            assert(k.push(s.last()).last() == s.last());
        } else {
            assert(flat_by(d, guard_block(f, h)) + Seq::<Row>::empty() =~= flat_by(d, guard_block(f, h)));
        }
    }
}

} // verus!
