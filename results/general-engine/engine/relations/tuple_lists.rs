//! Tuple lists as id columns (`ids[k][r]` is the row of input `k` in tuple `r`): the tuple they stand for, loading
//! and copying them, the one-input and NULL tuples, and exec views of the inputs' lengths.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::agent::relations::inputs_and_tuples::{NULL_ID, Env, env_ok, input_len, input_wf, Input};

verus! {

pub open spec fn ids_tuple(ids: Seq<Vec<u32>>, r: int) -> Seq<u32> {
    Seq::new(ids.len(), |k: int| ids[k]@[r])
}

pub open spec fn ids_len_ok(ids: Seq<Vec<u32>>, n: int) -> bool {
    forall|k: int| 0 <= k < ids.len() ==> (#[trigger] ids[k])@.len() == n
}

pub open spec fn ids_same(a: Seq<Vec<u32>>, b: Seq<Vec<u32>>) -> bool {
    &&& a.len() == b.len()
    &&& forall|k: int| 0 <= k < a.len() ==> (#[trigger] a[k])@ == b[k]@
}

/// Tuple `r` of the id lists, written into `tup` (no allocation).
pub fn load_tuple(ids: &Vec<Vec<u32>>, r: usize, tup: &mut Vec<u32>, Ghost(n): Ghost<int>)
    requires
        ids_len_ok(ids@, n),
        r < n,
        old(tup)@.len() == ids@.len(),
    ensures
        final(tup)@ == ids_tuple(ids@, r as int),
    no_unwind
{
    let m = ids.len();
    let mut k: usize = 0;
    while k < m
        invariant
            m == ids@.len(),
            ids_len_ok(ids@, n),
            r < n,
            k <= m,
            tup@.len() == m,
            forall|q: int| 0 <= q < k ==> #[trigger] tup@[q] == ids@[q]@[r as int],
        decreases m - k,
    {
        proof {
            assert(ids@[k as int]@.len() == n);
        }
        let id = ids[k][r];
        tup[k] = id;
        k = k + 1;
    }
    proof {
        assert(tup@ =~= ids_tuple(ids@, r as int));
    }
}

/// A copy of the id lists (shared with worker tasks).
pub fn copy_id_lists(ids: &Vec<Vec<u32>>) -> (r: Vec<Vec<u32>>)
    ensures ids_same(r@, ids@),
{
    let m = ids.len();
    let mut out: Vec<Vec<u32>> = Vec::with_capacity(m);
    let mut k: usize = 0;
    while k < m
        invariant
            m == ids@.len(),
            k <= m,
            out@.len() == k,
            forall|q: int| 0 <= q < k ==> (#[trigger] out@[q])@ == ids@[q]@,
        decreases m - k,
    {
        let l = &ids[k];
        let mut v: Vec<u32> = Vec::with_capacity(l.len());
        v.extend_from_slice(l.as_slice());
        proof {
            assert forall|j: int| 0 <= j < l@.len() implies #[trigger] v@[j] == l@[j] by {
                assert(vstd::pervasive::cloned::<u32>(l@[j], v@[j]));
            }
            assert(v@ =~= l@);
        }
        out.push(v);
        k = k + 1;
    }
    out
}

pub open spec fn single_tuple(n: nat, k: int, id: u32) -> Seq<u32> {
    Seq::new(n, |i: int| if i == k { id } else { NULL_ID })
}

pub open spec fn null_tuple(n: nat) -> Seq<u32> {
    Seq::new(n, |i: int| NULL_ID)
}

pub fn bools(n: usize, b: bool) -> (r: Vec<bool>)
    ensures r@.len() == n, forall|k: int| 0 <= k < n ==> #[trigger] r@[k] == b,
{
    let mut r: Vec<bool> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, r@.len() == i, forall|k: int| 0 <= k < i ==> #[trigger] r@[k] == b,
        decreases n - i,
    {
        r.push(b);
        i = i + 1;
    }
    r
}

pub proof fn lemma_input_len_bound<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int)
    requires env_ok(env, db), 0 <= k < env.inputs@.len(),
    ensures input_len(db, &env.inputs@[k]) < NULL_ID,
{
    assert(input_wf(db, &env.inputs@[k]));
}

pub fn input_len_exec<'a, 'b>(env: &Env<'a, 'b>, k: usize, Ghost(db): Ghost<Database>) -> (r: usize)
    requires env_ok(env, db), k < env.inputs@.len(),
    ensures r == input_len(db, &env.inputs@[k as int]),
{
    proof { assert(input_wf(db, &env.inputs@[k as int])); }
    match &env.inputs[k] {
        Input::Base(t) => {
            proof { assert(crate::agent::storage_access::base_tables::table_ok(env.tabs, db, *t as int)); }
            env.tabs.rows[*t]
        },
        Input::Mat(m) => m.len,
    }
}

pub fn inputs_nonempty<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>) -> (r: bool)
    requires env_ok(env, db),
    ensures r ==> forall|i: int| 0 <= i < env.inputs@.len() ==> input_len(db, &#[trigger] env.inputs@[i]) > 0,
{
    let n = env.inputs.len();
    let mut i: usize = 0;
    while i < n
        invariant
            env_ok(env, db),
            n == env.inputs@.len(),
            i <= n,
            forall|x: int| 0 <= x < i ==> input_len(db, &#[trigger] env.inputs@[x]) > 0,
        decreases n - i,
    {
        if input_len_exec(env, i, Ghost(db)) == 0 {
            return false;
        }
        i = i + 1;
    }
    true
}

pub open spec fn rt(x: u32) -> Seq<u32> {
    seq![x]
}

} // verus!
