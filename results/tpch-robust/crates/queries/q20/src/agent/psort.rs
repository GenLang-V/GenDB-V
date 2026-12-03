//! The name order of a large answer, in parallel (`par_sort`): `k` tasks (a power of two, at most the workers) each
//! sort the row indices of an even split of the rows (`out::msort`), then rounds of tasks merge neighbouring runs two
//! by two (`out::merge`) until one run is left. Run `i` of a round of width `w` holds, in name order, exactly the
//! indices of splits `i w .. (i + 1) w` (`runs_ok`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::out::{offs_ok, isorted, merge, msort};
use crate::agent::nkey::keys_ok;
use crate::agent::common::split::*;

verus! {

/// The indices `lo .. hi`.
pub open spec fn ident(lo: int, hi: int) -> Seq<usize> { Seq::new((hi - lo) as nat, |i: int| (lo + i) as usize) }

/// The runs of a round of width `w` (of `k` splits of `n` rows).
pub open spec fn runs_ok(b: Seq<u8>, o: Seq<usize>, n: int, k: int, w: int, runs: Seq<Vec<usize>>) -> bool {
    forall|i: int| 0 <= i < runs.len() ==> isorted(b, o, n, #[trigger] runs[i]@)
        && runs[i]@.to_multiset() == ident(split(n, k, i * w), split(n, k, (i + 1) * w)).to_multiset()
}

/// Adjacent index ranges join.
proof fn lemma_ident_join(a: int, b: int, c: int)
    requires 0 <= a <= b <= c,
    ensures ident(a, c).to_multiset() == ident(a, b).to_multiset().add(ident(b, c).to_multiset()),
{
    assert(ident(a, c) =~= ident(a, b) + ident(b, c));
    vstd::seq_lib::lemma_multiset_commutative(ident(a, b), ident(b, c));
}

/// One task: the sorted indices of `lo .. hi`.
pub struct SortTask {
    pub b: Arc<Vec<u8>>,
    pub o: Arc<Vec<usize>>,
    pub ky: Arc<Vec<u64>>,
    pub l: Ghost<int>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for SortTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool {
        offs_ok((*self.b)@, (*self.o)@, self.n as int) && keys_ok((*self.b)@, (*self.o)@, self.n as int, self.l@, (*self.ky)@)
            && self.lo <= self.hi <= self.n
    }

    open spec fn post(&self, r: Vec<usize>) -> bool {
        isorted((*self.b)@, (*self.o)@, self.n as int, r@)
            && r@.to_multiset() == ident(self.lo as int, self.hi as int).to_multiset()
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (r: Vec<usize>) {
        let SortTask { b, o, ky, l, n, lo, hi } = self;
        let mut idx: Vec<usize> = Vec::with_capacity(hi - lo);
        let mut i = lo;
        while i < hi
            invariant lo <= i <= hi, idx@ == ident(lo as int, i as int),
            decreases hi - i,
        {
            idx.push(i);
            i = i + 1;
            proof { assert(idx@ =~= ident(lo as int, i as int)); }
        }
        let m = idx.len();
        proof { assert(idx@.subrange(0, m as int) =~= idx@); }
        msort(&*b, &*o, n, &*ky, l, &idx, 0, m)
    }
}

/// One task: runs `2 i` and `2 i + 1` of a round, merged.
pub struct MergeTask {
    pub b: Arc<Vec<u8>>,
    pub o: Arc<Vec<usize>>,
    pub ky: Arc<Vec<u64>>,
    pub l: Ghost<int>,
    pub n: usize,
    pub runs: Arc<Vec<Vec<usize>>>,
    pub i: usize,
}

impl WorkerTask for MergeTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool {
        &&& offs_ok((*self.b)@, (*self.o)@, self.n as int)
        &&& keys_ok((*self.b)@, (*self.o)@, self.n as int, self.l@, (*self.ky)@)
        &&& self.i < 64 && 2 * self.i + 1 < (*self.runs)@.len()
        &&& isorted((*self.b)@, (*self.o)@, self.n as int, (*self.runs)@[2 * self.i]@)
        &&& isorted((*self.b)@, (*self.o)@, self.n as int, (*self.runs)@[2 * self.i + 1]@)
        &&& (*self.runs)@[2 * self.i]@.len() + (*self.runs)@[2 * self.i + 1]@.len() <= usize::MAX
    }

    open spec fn post(&self, r: Vec<usize>) -> bool {
        isorted((*self.b)@, (*self.o)@, self.n as int, r@)
            && r@.to_multiset() == (*self.runs)@[2 * self.i]@.to_multiset().add((*self.runs)@[2 * self.i + 1]@.to_multiset())
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.i as u64, self.i as u64)
    }

    fn run(self) -> (r: Vec<usize>) {
        let MergeTask { b, o, ky, l, n, runs, i } = self;
        let rv: &Vec<Vec<usize>> = &*runs;
        merge(&*b, &*o, n, &*ky, l, &rv[2 * i], &rv[2 * i + 1])
    }
}

/// The largest power of two at most `workers`.
fn pow2_at_most(workers: usize) -> (k: usize)
    requires 1 <= workers <= MAX_WORKERS,
    ensures 1 <= k <= workers, k == 1 || k == 2 || k == 4 || k == 8 || k == 16 || k == 32 || k == 64,
{
    let mut k: usize = 1;
    while k * 2 <= workers && k < 64
        invariant 1 <= k <= workers, k == 1 || k == 2 || k == 4 || k == 8 || k == 16 || k == 32 || k == 64,
        decreases 64 - k,
    {
        k = k * 2;
    }
    k
}

/// The indices `0 .. n` in name order, by up to `workers` parallel tasks.
pub fn par_sort(b: &Arc<Vec<u8>>, o: &Arc<Vec<usize>>, n: usize, ky: &Arc<Vec<u64>>, Ghost(l): Ghost<int>, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<Vec<usize>, WorkerFailure>)
    requires offs_ok((**b)@, (**o)@, n as int), keys_ok((**b)@, (**o)@, n as int, l, (**ky)@), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(s) ==> isorted((**b)@, (**o)@, n as int, s@) && s@.to_multiset() == ident(0, n as int).to_multiset(),
{
    let ghost (bv, ov) = ((**b)@, (**o)@);
    let k = pow2_at_most(workers);
    // the sorted splits
    let mut tasks: Vec<SortTask> = Vec::new();
    let mut t: usize = 0;
    while t < k
        invariant
            offs_ok(bv, ov, n as int), (**b)@ == bv, (**o)@ == ov, keys_ok(bv, ov, n as int, l, (**ky)@), 1 <= k <= MAX_WORKERS, t <= k, tasks@.len() == t,
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre() && (*tasks@[i].b)@ == bv && (*tasks@[i].o)@ == ov
                && tasks@[i].n == n && tasks@[i].lo as int == split(n as int, k as int, i) && tasks@[i].hi as int == split(n as int, k as int, i + 1),
        decreases k - t,
    {
        let lo = split_exec(n, k, t);
        let hi = split_exec(n, k, t + 1);
        proof { lemma_split(n as int, k as int, t as int, t as int + 1); }
        tasks.push(SortTask { b: b.clone(), o: o.clone(), ky: ky.clone(), l: Ghost(l), n, lo, hi });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let runs0 = match fork_join(dispatch, tasks) {
        Ok(x) => x,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|i: int| 0 <= i < runs0@.len() implies isorted(bv, ov, n as int, #[trigger] runs0@[i]@)
            && runs0@[i]@.to_multiset() == ident(split(n as int, k as int, i * 1), split(n as int, k as int, (i + 1) * 1)).to_multiset() by {
            assert(tv[i].post(runs0@[i]));
            assert(i * 1 == i && (i + 1) * 1 == i + 1);
        }
    }
    // rounds of merges: `m` runs of width `w`, `m * w == k`
    let mut runs = runs0;
    let mut m: usize = k;
    let ghost mut w: int = 1;
    while m > 1
        invariant
            offs_ok(bv, ov, n as int), (**b)@ == bv, (**o)@ == ov, keys_ok(bv, ov, n as int, l, (**ky)@), 1 <= k <= MAX_WORKERS,
            k == 1 || k == 2 || k == 4 || k == 8 || k == 16 || k == 32 || k == 64,
            1 <= m <= k, m * w == k, w >= 1, runs@.len() == m,
            m == 1 || m == 2 || m == 4 || m == 8 || m == 16 || m == 32 || m == 64,
            runs_ok(bv, ov, n as int, k as int, w, runs@),
        decreases m,
    {
        let half = m / 2;
        let ra = Arc::new(runs);
        let ghost rv = (*ra)@;
        let mut mt: Vec<MergeTask> = Vec::new();
        let mut i: usize = 0;
        while i < half
            invariant
                offs_ok(bv, ov, n as int), (**b)@ == bv, (**o)@ == ov, keys_ok(bv, ov, n as int, l, (**ky)@), (*ra)@ == rv, rv.len() == m, half * 2 == m,
                runs_ok(bv, ov, n as int, k as int, w, rv), m * w == k, w >= 1, 1 <= k <= MAX_WORKERS, m <= 64,
                i <= half, mt@.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] mt@[j]).pre() && mt@[j].i == j && (*mt@[j].runs)@ == rv
                    && (*mt@[j].b)@ == bv && (*mt@[j].o)@ == ov && mt@[j].n == n,
            decreases half - i,
        {
            proof {
                let (x, y) = (rv[2 * i as int]@, rv[2 * i as int + 1]@);
                let (a, c, d) = (split(n as int, k as int, 2 * i * w), split(n as int, k as int, (2 * i + 1) * w), split(n as int, k as int, (2 * i + 2) * w));
                assert((2 * i + 1) * w <= k) by (nonlinear_arith) requires 2 * i + 2 <= m, m * w == k, w >= 1;
                assert(2 * i * w <= (2 * i + 1) * w && (2 * i + 1) * w <= (2 * i + 2) * w) by (nonlinear_arith) requires w >= 1, i >= 0;
                assert((2 * i + 2) * w <= k) by (nonlinear_arith) requires 2 * i + 2 <= m, m * w == k, w >= 1;
                assert(2 * (i as int) * w >= 0) by (nonlinear_arith) requires w >= 1, i >= 0;
                lemma_split(n as int, k as int, 2 * i * w, (2 * i + 1) * w);
                lemma_split(n as int, k as int, (2 * i + 1) * w, (2 * i + 2) * w);
                assert(((2 * i as int) + 1) * w == (2 * i + 1) * w);
                assert(x.to_multiset() == ident(a, c).to_multiset());
                assert(y.to_multiset() == ident(c, d).to_multiset());
                x.to_multiset_ensures();
                y.to_multiset_ensures();
                ident(a, c).to_multiset_ensures();
                ident(c, d).to_multiset_ensures();
                assert(x.len() + y.len() == d - a);
            }
            let task = MergeTask { b: b.clone(), o: o.clone(), ky: ky.clone(), l: Ghost(l), n, runs: ra.clone(), i };
            proof {
                assert(isorted(bv, ov, n as int, rv[2 * i as int]@));
                assert(isorted(bv, ov, n as int, rv[2 * i as int + 1]@));
                assert(task.pre());
            }
            mt.push(task);
            i = i + 1;
        }
        let ghost mtv = mt@;
        let next = match fork_join(dispatch, mt) {
            Ok(x) => x,
            Err(e) => { return Err(e); },
        };
        proof {
            assert forall|j: int| 0 <= j < next@.len() implies isorted(bv, ov, n as int, #[trigger] next@[j]@)
                && next@[j]@.to_multiset() == ident(split(n as int, k as int, j * (2 * w)), split(n as int, k as int, (j + 1) * (2 * w))).to_multiset() by {
                assert(mtv[j].post(next@[j]));
                let (a, c, d) = (split(n as int, k as int, 2 * j * w), split(n as int, k as int, (2 * j + 1) * w), split(n as int, k as int, (2 * j + 2) * w));
                assert((2 * j + 2) * w <= k) by (nonlinear_arith) requires 2 * j + 2 <= m, m * w == k, w >= 1;
                assert(2 * j * w <= (2 * j + 1) * w && (2 * j + 1) * w <= (2 * j + 2) * w) by (nonlinear_arith) requires w >= 1, j >= 0;
                assert(2 * j * w >= 0) by (nonlinear_arith) requires w >= 1, j >= 0;
                lemma_split(n as int, k as int, 2 * j * w, (2 * j + 1) * w);
                lemma_split(n as int, k as int, (2 * j + 1) * w, (2 * j + 2) * w);
                lemma_ident_join(a, c, d);
                assert(j * (2 * w) == 2 * j * w) by (nonlinear_arith);
                assert((j + 1) * (2 * w) == (2 * j + 2) * w) by (nonlinear_arith);
                assert((2 * j + 1) * w == (2 * j + 1) * w);
            }
            let w2 = 2 * w;
            assert(half * w2 == k) by (nonlinear_arith) requires half * 2 == m, m * w == k, w2 == 2 * w;
            w = w2;
        }
        runs = next;
        m = half;
    }
    proof {
        assert(w == k) by (nonlinear_arith) requires m == 1, m * w == k;
        lemma_split(n as int, k as int, 0, k as int);
        assert(0 * w == 0 && (0 + 1) * w == k);
    }
    let ghost last = runs@[0];
    let mut runs = runs;
    match runs.pop() {
        Some(r) => {
            proof { assert(r@ == last@); }
            Ok(r)
        },
        None => {
            proof { assert(false); }
            Ok(Vec::new())
        },
    }
}

} // verus!
