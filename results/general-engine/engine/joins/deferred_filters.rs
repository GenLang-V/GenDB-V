//! Deferred input filters of a FROM block: when every conjunct reading only one base input compiles into one scan
//! kernel without LIKE (`scan_kernels::kernel_conj`), the input's candidates need not be listed up front. The kernel is
//! then a candidate test (`from_block::lazy_ok`: `True` on a row exactly when the row is a candidate) that join steps
//! evaluate only on the rows they reach (an index probe evaluates it on the rows of each key's bucket); the
//! candidates are listed (`lazy_rows`, one parallel scan) only when a step needs them. The ghost list `cands_upto`
//! stands for the candidates in the proofs of steps that never list them.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{
    cand_ok, cands_ok, lemma_cand_lt, setup_ok, mview, lazy_ok, filter_list, flist_ok, lemma_inset_pre, lemma_cand_iff
};
use crate::agent::filters::scan_kernels::{
    Kern, kv, kernel_conj, kern_plain, kern_rows, handled_true, wconj_true, pre_exact
};
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::relations::tuple_lists::{input_len_exec, inputs_nonempty, lemma_input_len_bound, single_tuple};
use crate::agent::planning::subquery_conjunct_plans::{SubEntry, Subs, subs_ok};

verus! {

/// The candidates of input `k` among the rows `0 .. n`, increasing (ghost: it is never built).
pub open spec fn cands_upto<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, k: int, n: nat) -> Seq<u32>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let c = cands_upto(db, env, pv, ms, k, (n - 1) as nat);
        if cand_ok(db, env, pv, ms, k, (n - 1) as u32) { c.push((n - 1) as u32) } else { c }
    }
}

proof fn lemma_cands_upto<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, k: int, n: nat)
    requires n < NULL_ID,
    ensures
        cands_upto(db, env, pv, ms, k, n).len() <= n,
        forall|i: int| 0 <= i < cands_upto(db, env, pv, ms, k, n).len() ==>
            (#[trigger] cands_upto(db, env, pv, ms, k, n)[i] as int) < n
            && cand_ok(db, env, pv, ms, k, cands_upto(db, env, pv, ms, k, n)[i]),
        forall|i1: int, i2: int| 0 <= i1 < i2 < cands_upto(db, env, pv, ms, k, n).len() ==>
            #[trigger] cands_upto(db, env, pv, ms, k, n)[i1] < #[trigger] cands_upto(db, env, pv, ms, k, n)[i2],
        forall|id: u32| (id as int) < n && #[trigger] cand_ok(db, env, pv, ms, k, id) ==>
            exists|i: int| 0 <= i < cands_upto(db, env, pv, ms, k, n).len() && cands_upto(db, env, pv, ms, k, n)[i] == id,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        let c = cands_upto(db, env, pv, ms, k, m);
        lemma_cands_upto(db, env, pv, ms, k, m);
        let c2 = cands_upto(db, env, pv, ms, k, n);
        let x = (n - 1) as u32;
        assert(x as int == n - 1);
        if cand_ok(db, env, pv, ms, k, x) {
            assert(c2 == c.push(x));
            assert forall|i: int| 0 <= i < c2.len() implies (#[trigger] c2[i] as int) < n && cand_ok(db, env, pv, ms, k, c2[i]) by {
                if i < c.len() { assert(c2[i] == c[i]); }
            }
            assert forall|i1: int, i2: int| 0 <= i1 < i2 < c2.len() implies #[trigger] c2[i1] < #[trigger] c2[i2] by {
                if i2 < c.len() { assert(c2[i1] == c[i1] && c2[i2] == c[i2]); } else { assert(c2[i1] == c[i1]); }
            }
            assert forall|id: u32| (id as int) < n && #[trigger] cand_ok(db, env, pv, ms, k, id) implies
                exists|i: int| 0 <= i < c2.len() && c2[i] == id by {
                if (id as int) < m {
                    let i = choose|i: int| 0 <= i < c.len() && c[i] == id;
                    assert(c2[i] == id);
                } else {
                    assert(id == x);
                    assert(c2[c.len() as int] == id);
                }
            }
        } else {
            assert(c2 == c);
            assert forall|id: u32| (id as int) < n && #[trigger] cand_ok(db, env, pv, ms, k, id) implies
                exists|i: int| 0 <= i < c2.len() && c2[i] == id by {
                if (id as int) == m { assert(id == x); }
            }
        }
    }
}

pub proof fn lemma_lazy_cands<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, k: int)
    requires
        env_ok(env, db),
        0 <= k < env.inputs@.len(),
    ensures
        cands_ok(db, env, pv, ms, k, cands_upto(db, env, pv, ms, k, input_len(db, &env.inputs@[k]))),
{
    let n = input_len(db, &env.inputs@[k]);
    lemma_input_len_bound(db, env, k);
    lemma_cands_upto(db, env, pv, ms, k, n);
    let c = cands_upto(db, env, pv, ms, k, n);
    assert forall|id: u32| #[trigger] cand_ok(db, env, pv, ms, k, id) implies exists|i: int| 0 <= i < c.len() && c[i] == id by {
        lemma_cand_lt(db, env, pv, ms, k, id);
    }
}

/// The deferred filter of base input `k`: one kernel without LIKE for every conjunct of its filter list (`None` when
/// some conjunct has no such kernel, or the input is empty).
pub fn lazy_filter<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, masks: &Vec<Vec<bool>>, k: usize, len: usize,
    Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>) -> (r: Option<Kern>)
    requires
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        len == input_len(db, &env.inputs@[k as int]),
    ensures
        r matches Some(kn) ==> lazy_ok(db, env, conj_views(conjs@), ms, k as int, kn),
{
    let ghost pv = conj_views(conjs@);
    let n = env.inputs.len();
    let fl = filter_list(env, conjs, subs, masks, k, len, Ghost(db), Ghost(ms));
    proof { lemma_input_len_bound(db, env, k as int); }
    // The conjuncts the kernels may take: the plain ones, and the IN conjuncts planned as integer sets.
    let rows = inputs_nonempty(env, Ghost(db));
    let nf = fl.len();
    let mut elig: Vec<bool> = Vec::with_capacity(nf);
    let mut pre: Vec<Option<Kern>> = Vec::with_capacity(nf);
    let mut q: usize = 0;
    while q < nf
        invariant
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            setup_ok(db, env, pv, ms),
            pv == conj_views(conjs@),
            flist_ok(ms, n as nat, k as int, fl@),
            n == env.inputs@.len(),
            k < n,
            env.inputs@[k as int] is Base,
            rows ==> forall|i: int| 0 <= i < env.inputs@.len() ==> input_len(db, &#[trigger] env.inputs@[i]) > 0,
            nf == fl@.len(),
            q <= nf,
            elig@.len() == q,
            pre@.len() == q,
            subs.entries@.len() == conjs@.len(),
            forall|x: int| 0 <= x < fl@.len() ==> (#[trigger] fl@[x]) < conjs@.len(),
            forall|x: int| 0 <= x < q && (#[trigger] pre@[x]) is Some ==>
                elig@[x] && pre_exact(db, env, k as int, conjs@, fl@, x, pre@[x]->Some_0),
        decreases nf - q,
    {
        let j = fl[q];
        let (e, g) = match &subs.entries[j] {
            SubEntry::Plain => (true, None),
            SubEntry::InSet { key, set, neg } => {
                let b = if rows { crate::agent::filters::scan_kernels::bits_kern(env, k, key, set, *neg, Ghost(db)) } else { None };
                match b {
                    Some(kn) => {
                        proof { lemma_inset_pre(db, env, conjs@, subs, ms, k as int, fl@, q as int, kn, **key, *set, *neg); }
                        (true, Some(kn))
                    },
                    None => (false, None),
                }
            },
            _ => (false, None),
        };
        elig.push(e);
        pre.push(g);
        q = q + 1;
    }
    let (kn, hm) = kernel_conj(env, k, conjs, &fl, &elig, pre, Ghost(db))?;
    if !kern_plain(&kn) {
        return None;
    }
    // Every conjunct of the filter list must be handled by the kernel.
    let mut x: usize = 0;
    while x < nf
        invariant
            nf == fl@.len(),
            hm@.len() == nf,
            x <= nf,
            forall|y: int| 0 <= y < x ==> #[trigger] hm@[y],
        decreases nf - x,
    {
        if !hm[x] {
            return None;
        }
        x = x + 1;
    }
    proof {
        assert forall|id: u32| (id as int) < input_len(db, &env.inputs@[k as int]) implies
            (#[trigger] kv(kn, id as int) == Truth::True) == cand_ok(db, env, pv, ms, k as int, id) by {
            assert(crate::agent::filters::scan_kernels::acc_true(Some(kn), id) == handled_true(db, env, k as int, conjs@, fl@, hm@, id));
            lemma_cand_iff(db, env, pv, ms, k as int, id, fl@);
            let st = single_tuple(n as nat, k as int, id);
            assert forall|y: int| 0 <= y < fl@.len() implies
                #[trigger] wconj_true(db, env, k as int, conjs@, fl@, y, id) == conj_true(db, env, st, pv[fl@[y] as int]) by {
                assert(pv[fl@[y] as int] == view_pred(*conjs@[fl@[y] as int]));
            }
            if kv(kn, id as int) == Truth::True {
                assert forall|y: int| 0 <= y < fl@.len() implies #[trigger] conj_true(db, env, st, pv[fl@[y] as int]) by {
                    assert(hm@[y]);
                    assert(wconj_true(db, env, k as int, conjs@, fl@, y, id));
                }
            }
            if cand_ok(db, env, pv, ms, k as int, id) {
                assert forall|y: int| 0 <= y < fl@.len() && hm@[y] implies #[trigger] wconj_true(db, env, k as int, conjs@, fl@, y, id) by {
                    assert(conj_true(db, env, st, pv[fl@[y] as int]));
                }
            }
        }
    }
    Some(kn)
}

/// The candidates of input `k` listed from its deferred filter (one scan, on up to `workers` tasks).
pub fn lazy_rows<'a, 'b>(env: &Env<'a, 'b>, k: usize, kn: Kern, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>) -> (r: Option<Vec<u32>>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        1 <= workers <= MAX_WORKERS,
        lazy_ok(db, env, pv, ms, k as int, kn),
    ensures
        r matches Some(c) ==> cands_ok(db, env, pv, ms, k as int, c@),
{
    let ghost kg = kn;
    let len = input_len_exec(env, k, Ghost(db));
    proof { lemma_input_len_bound(db, env, k as int); }
    let ids = kern_rows(kn, len, workers, dispatch)?;
    proof {
        assert forall|i: int| 0 <= i < ids@.len() implies cand_ok(db, env, pv, ms, k as int, #[trigger] ids@[i]) by {
            assert(ids@.contains(ids@[i]));
            assert((kv(kg, ids@[i] as int) == Truth::True) == cand_ok(db, env, pv, ms, k as int, ids@[i]));
        }
        assert forall|id: u32| #[trigger] cand_ok(db, env, pv, ms, k as int, id) implies
            exists|i: int| 0 <= i < ids@.len() && ids@[i] == id by {
            lemma_cand_lt(db, env, pv, ms, k as int, id);
            assert((kv(kg, id as int) == Truth::True) == cand_ok(db, env, pv, ms, k as int, id));
            assert(ids@.contains(id));
        }
        assert(ids@.len() <= len) by {
            lemma_incr_len(ids@, len as int);
        }
    }
    Some(ids)
}

proof fn lemma_incr_len(v: Seq<u32>, len: int)
    requires
        len >= 0,
        forall|i: int, j: int| 0 <= i < j < v.len() ==> v[i] < v[j],
        forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i] as int) < len,
    ensures v.len() <= len,
    decreases v.len(),
{
    if v.len() > 0 {
        let w = v.drop_last();
        assert forall|i: int| 0 <= i < w.len() implies (#[trigger] w[i] as int) < v.last() by {
            assert(w[i] == v[i]);
            assert(v[i] < v[v.len() - 1]);
        }
        assert forall|i: int, j: int| 0 <= i < j < w.len() implies w[i] < w[j] by {
            assert(w[i] == v[i] && w[j] == v[j]);
        }
        lemma_incr_len(w, v.last() as int);
    }
}

} // verus!
