//! Merge sort of `(key, value)` pairs by key: the output is a permutation of the input (the same multiset), in
//! non-decreasing key order (the order is not proved: callers rely only on the permutation).
use vstd::prelude::*;
use vstd::multiset::Multiset;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};

verus! {

/// `a` and `b` merged by key.
pub fn merge(a: Vec<(i64, usize)>, b: Vec<(i64, usize)>) -> (c: Vec<(i64, usize)>)
    ensures c@.to_multiset() == a@.to_multiset().add(b@.to_multiset()),
{
    let mut c: Vec<(i64, usize)> = if a.len() <= usize::MAX - b.len() { Vec::with_capacity(a.len() + b.len()) } else { Vec::new() };
    let mut i: usize = 0;
    let mut j: usize = 0;
    proof {
        let e = Seq::<(i64, usize)>::empty();
        e.to_multiset_ensures();
        assert(a@.take(0) =~= e);
        assert(b@.take(0) =~= e);
        assert(c@ =~= e);
        assert(e.to_multiset() =~= Multiset::<(i64, usize)>::empty());
        assert(c@.to_multiset() =~= a@.take(0).to_multiset().add(b@.take(0).to_multiset()));
    }
    while i < a.len() || j < b.len()
        invariant
            i <= a@.len(),
            j <= b@.len(),
            c@.to_multiset() == a@.take(i as int).to_multiset().add(b@.take(j as int).to_multiset()),
        decreases a@.len() - i + b@.len() - j,
    {
        if j >= b.len() || (i < a.len() && a[i].0 <= b[j].0) {
            let x = a[i];
            proof {
                assert(a@.take(i + 1) =~= a@.take(i as int).push(x));
                vstd::seq_lib::to_multiset_build(a@.take(i as int), x);
                vstd::seq_lib::to_multiset_build(c@, x);
            }
            c.push(x);
            i = i + 1;
            proof {
                assert(c@.to_multiset() =~= a@.take(i as int).to_multiset().add(b@.take(j as int).to_multiset()));
            }
        } else {
            let x = b[j];
            proof {
                assert(b@.take(j + 1) =~= b@.take(j as int).push(x));
                vstd::seq_lib::to_multiset_build(b@.take(j as int), x);
                vstd::seq_lib::to_multiset_build(c@, x);
            }
            c.push(x);
            j = j + 1;
            proof {
                assert(c@.to_multiset() =~= a@.take(i as int).to_multiset().add(b@.take(j as int).to_multiset()));
            }
        }
    }
    proof {
        assert(a@.take(a@.len() as int) =~= a@);
        assert(b@.take(b@.len() as int) =~= b@);
    }
    c
}

/// `v` sorted by key (a permutation of `v`).
pub fn msort(v: Vec<(i64, usize)>) -> (r: Vec<(i64, usize)>)
    ensures r@.to_multiset() == v@.to_multiset(),
    decreases v@.len(),
{
    if v.len() <= 1 {
        return v;
    }
    let ghost whole = v@;
    let mut left = v;
    let half = left.len() / 2;
    let right = left.split_off(half);
    proof {
        assert(whole =~= left@ + right@);
        vstd::seq_lib::lemma_multiset_commutative(left@, right@);
    }
    let l = msort(left);
    let r = msort(right);
    merge(l, r)
}

/// Fewest pairs per parallel sort task.
pub const PAR_SORT_MIN: usize = 16384;

/// Whether the keys of `v` strictly increase (then `v` needs no sort).
pub fn keys_increase(v: &Vec<(i64, usize)>) -> (r: bool)
{
    let mut i: usize = 1;
    while i < v.len()
        invariant i >= 1,
        decreases v@.len() - i,
    {
        if v[i - 1].0 >= v[i].0 {
            return false;
        }
        i = i + 1;
    }
    true
}

/// One parallel sort task: its chunk, sorted.
pub struct SortTask {
    pub v: Vec<(i64, usize)>,
}

impl WorkerTask for SortTask {
    type Output = Vec<(i64, usize)>;

    open spec fn pre(&self) -> bool {
        true
    }

    open spec fn post(&self, out: Vec<(i64, usize)>) -> bool {
        out@.to_multiset() == self.v@.to_multiset()
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.v.len() as u64)
    }

    fn run(self) -> (out: Vec<(i64, usize)>) {
        msort(self.v)
    }
}

/// The pairs of all sequences of `p`, as one multiset.
pub open spec fn ms_seqs(p: Seq<Seq<(i64, usize)>>) -> Multiset<(i64, usize)>
    decreases p.len(),
{
    if p.len() == 0 { Multiset::empty() } else { ms_seqs(p.drop_last()).add(p.last().to_multiset()) }
}

pub open spec fn task_seqs(t: Seq<SortTask>) -> Seq<Seq<(i64, usize)>> {
    t.map_values(|x: SortTask| x.v@)
}

pub open spec fn vec_seqs(t: Seq<Vec<(i64, usize)>>) -> Seq<Seq<(i64, usize)>> {
    t.map_values(|x: Vec<(i64, usize)>| x@)
}

/// Sequences with equal multisets, position by position, have equal multisets together.
pub proof fn lemma_ms_seqs_eq(p: Seq<Seq<(i64, usize)>>, q: Seq<Seq<(i64, usize)>>)
    requires p.len() == q.len(), forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i]).to_multiset() == q[i].to_multiset(),
    ensures ms_seqs(p) == ms_seqs(q),
    decreases p.len(),
{
    if p.len() > 0 {
        lemma_ms_seqs_eq(p.drop_last(), q.drop_last());
        assert(p.last().to_multiset() == q.last().to_multiset()) by {
            assert(p[p.len() - 1].to_multiset() == q[p.len() - 1].to_multiset());
        }
    }
}

/// The parts of a vector, sorted in parallel chunks and merged pairwise (a permutation of `v`). One worker or few
/// pairs: `msort` on the calling thread.
pub fn par_sort(v: Vec<(i64, usize)>, workers: usize, dispatch: &mut Dispatch) -> (r: Vec<(i64, usize)>)
    requires 1 <= workers <= MAX_WORKERS,
    ensures r@.to_multiset() == v@.to_multiset(),
{
    let ghost whole = v@.to_multiset();
    let n = v.len();
    let mut nt = 2 * workers;
    if n / PAR_SORT_MIN < nt {
        nt = n / PAR_SORT_MIN;
    }
    if workers < 2 || nt < 2 {
        return msort(v);
    }
    proof {
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(n as int, 2, nt as int);
    }
    let chunk = n / nt + 1;
    let mut rest = v;
    let mut tasks: Vec<SortTask> = Vec::new();
    proof {
        assert(task_seqs(tasks@) =~= Seq::<Seq<(i64, usize)>>::empty());
        assert(ms_seqs(task_seqs(tasks@)) =~= Multiset::<(i64, usize)>::empty());
        assert(rest@.to_multiset().add(ms_seqs(task_seqs(tasks@))) =~= whole);
    }
    while rest.len() > chunk
        invariant
            chunk >= 1,
            rest@.to_multiset().add(ms_seqs(task_seqs(tasks@))) == whole,
        decreases rest@.len(),
    {
        let at = rest.len() - chunk;
        let ghost before = rest@;
        let ghost t0 = tasks@;
        let tail = rest.split_off(at);
        proof {
            assert(before =~= rest@ + tail@);
            vstd::seq_lib::lemma_multiset_commutative(rest@, tail@);
        }
        let ghost tv = tail@;
        tasks.push(SortTask { v: tail });
        proof {
            assert(task_seqs(tasks@) =~= task_seqs(t0).push(tv));
            assert(task_seqs(t0).push(tv).drop_last() =~= task_seqs(t0));
            assert(rest@.to_multiset().add(ms_seqs(task_seqs(tasks@))) =~= whole);
        }
    }
    let ghost t0 = tasks@;
    let ghost rv = rest@;
    tasks.push(SortTask { v: rest });
    proof {
        assert(task_seqs(tasks@) =~= task_seqs(t0).push(rv));
        assert(task_seqs(t0).push(rv).drop_last() =~= task_seqs(t0));
        assert(ms_seqs(task_seqs(tasks@)) =~= whole);
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => {
            proof { assert(false); }
            return Vec::new();
        },
    };
    proof {
        assert forall|i: int| 0 <= i < task_seqs(tv).len() implies (#[trigger] task_seqs(tv)[i]).to_multiset()
            == vec_seqs(outs@)[i].to_multiset() by {
            assert(tv[i].post(outs@[i]));
        }
        lemma_ms_seqs_eq(task_seqs(tv), vec_seqs(outs@));
    }
    let mut parts = outs;
    while parts.len() > 1
        invariant ms_seqs(vec_seqs(parts@)) == whole,
        decreases parts@.len(),
    {
        let ghost l0 = parts@.len();
        let mut next: Vec<Vec<(i64, usize)>> = Vec::new();
        proof {
            assert(vec_seqs(next@) =~= Seq::<Seq<(i64, usize)>>::empty());
            assert(ms_seqs(vec_seqs(next@)) =~= Multiset::<(i64, usize)>::empty());
            assert(ms_seqs(vec_seqs(parts@)).add(ms_seqs(vec_seqs(next@))) =~= whole);
        }
        while parts.len() >= 2
            invariant
                ms_seqs(vec_seqs(parts@)).add(ms_seqs(vec_seqs(next@))) == whole,
                2 * next@.len() + parts@.len() == l0,
            decreases parts@.len(),
        {
            let ghost p0 = parts@;
            let ghost n0 = next@;
            let a = match parts.pop() { Some(x) => x, None => Vec::new() };
            let ghost p1 = parts@;
            let b = match parts.pop() { Some(x) => x, None => Vec::new() };
            proof {
                assert(vec_seqs(p0).drop_last() =~= vec_seqs(p1));
                assert(vec_seqs(p0).last() == a@);
                assert(vec_seqs(p1).drop_last() =~= vec_seqs(parts@));
                assert(vec_seqs(p1).last() == b@);
            }
            let c = merge(b, a);
            next.push(c);
            proof {
                assert(vec_seqs(next@) =~= vec_seqs(n0).push(c@));
                assert(vec_seqs(n0).push(c@).drop_last() =~= vec_seqs(n0));
                assert(ms_seqs(vec_seqs(p0)) == ms_seqs(vec_seqs(p1)).add(a@.to_multiset()));
                assert(ms_seqs(vec_seqs(p1)) == ms_seqs(vec_seqs(parts@)).add(b@.to_multiset()));
                assert(ms_seqs(vec_seqs(next@)) == ms_seqs(vec_seqs(n0)).add(c@.to_multiset()));
                assert(ms_seqs(vec_seqs(parts@)).add(ms_seqs(vec_seqs(next@))) =~= whole);
            }
        }
        if parts.len() == 1 {
            let ghost p0 = parts@;
            let ghost n0 = next@;
            let a = match parts.pop() { Some(x) => x, None => Vec::new() };
            proof {
                assert(vec_seqs(p0).drop_last() =~= vec_seqs(parts@));
                assert(vec_seqs(p0).last() == a@);
                assert(vec_seqs(parts@) =~= Seq::<Seq<(i64, usize)>>::empty());
            }
            next.push(a);
            proof {
                assert(vec_seqs(next@) =~= vec_seqs(n0).push(a@));
                assert(vec_seqs(n0).push(a@).drop_last() =~= vec_seqs(n0));
                assert(ms_seqs(vec_seqs(parts@)) =~= Multiset::<(i64, usize)>::empty());
            }
        } else {
            proof {
                assert(vec_seqs(parts@) =~= Seq::<Seq<(i64, usize)>>::empty());
                assert(ms_seqs(vec_seqs(parts@)) =~= Multiset::<(i64, usize)>::empty());
            }
        }
        proof {
            assert(ms_seqs(vec_seqs(next@)) =~= whole);
        }
        parts = next;
    }
    let ghost pf = parts@;
    match parts.pop() {
        Some(r) => {
            proof {
                assert(vec_seqs(pf).drop_last() =~= Seq::<Seq<(i64, usize)>>::empty());
                assert(ms_seqs(vec_seqs(pf).drop_last()) =~= Multiset::<(i64, usize)>::empty());
                assert(vec_seqs(pf).last() == r@);
                assert(r@.to_multiset() =~= whole);
            }
            r
        },
        None => {
            let e: Vec<(i64, usize)> = Vec::new();
            proof {
                assert(vec_seqs(pf) =~= Seq::<Seq<(i64, usize)>>::empty());
                e@.to_multiset_ensures();
                assert(e@.to_multiset() =~= Multiset::<(i64, usize)>::empty());
            }
            e
        },
    }
}

} // verus!
