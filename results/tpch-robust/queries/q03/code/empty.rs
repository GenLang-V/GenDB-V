//! Cheap proofs that the answer has no group: no order dated before `$2`, no lineitem row shipped after `$2`, or no
//! customer of segment `$1`. For a date column, evenly spaced sample rows decide whether a full check is worth
//! running: a sampled row that passes ends the test at once (going on needs no proof); otherwise tasks over ranges of
//! the column either find a passing row or prove that none passes. A query whose date filter leaves nothing then costs
//! one scan of a 4-byte column instead of the whole join.
use vstd::prelude::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::plan::{split_at, lemma_split};
use crate::agent::common::bits::*;

verus! {

/// Row `i` of a date column passes: before `d` (`below`) or after `d`.
pub open spec fn passes(col: Seq<i32>, i: int, d: i32, below: bool) -> bool {
    if below { col[i] < d } else { col[i] > d }
}

/// No row of `lo..hi` passes.
pub open spec fn none_pass(col: Seq<i32>, lo: int, hi: int, d: i32, below: bool) -> bool {
    forall|i: int| lo <= i < hi ==> !#[trigger] passes(col, i, d, below)
}

fn pass_exec(col: &'static [i32], i: usize, d: i32, below: bool) -> (b: bool)
    requires i < col@.len(),
    ensures b == passes(col@, i as int, d, below),
    no_unwind
{
    if below { col[i] < d } else { col[i] > d }
}

/// Some of 256 evenly spaced rows passes (a hint only: `true` proves nothing).
fn sample_passes(col: &'static [i32], n: usize, d: i32, below: bool) -> bool
    requires col@.len() == n,
{
    if n == 0 {
        return false;
    }
    let step = n / 256 + 1;
    let mut i: usize = 0;
    while i < n
        invariant col@.len() == n, step >= 1,
        decreases n - i,
    {
        if pass_exec(col, i, d, below) {
            return true;
        }
        if n - i <= step {
            return false;
        }
        i = i + step;
    }
    false
}

/// One task: whether a row of `lo..hi` passes (it stops at the first one).
pub struct AnyTask {
    pub col: &'static [i32],
    pub lo: usize,
    pub hi: usize,
    pub d: i32,
    pub below: bool,
}

impl WorkerTask for AnyTask {
    type Output = bool;

    open spec fn pre(&self) -> bool {
        self.lo <= self.hi <= self.col@.len()
    }

    open spec fn post(&self, out: bool) -> bool {
        !out ==> none_pass(self.col@, self.lo as int, self.hi as int, self.d, self.below)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: bool) {
        let mut i = self.lo;
        while i < self.hi
            invariant
                self.lo <= i <= self.hi, self.hi <= self.col@.len(),
                none_pass(self.col@, self.lo as int, i as int, self.d, self.below),
            decreases self.hi - i,
        {
            if pass_exec(self.col, i, self.d, self.below) {
                return true;
            }
            i = i + 1;
        }
        false
    }
}

/// Whether some row of the date column passes; `false` proves that none does.
pub fn any_passes(col: &'static [i32], n: usize, d: i32, below: bool, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<bool, WorkerFailure>)
    requires col@.len() == n, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(false) ==> none_pass(col@, 0, n as int, d, below),
{
    if sample_passes(col, n, d, below) {
        return Ok(true);
    }
    // at least 64K rows per task
    let want = n / 65536 + 1;
    let nt = if want < workers { want } else { workers };
    let q = n / nt;
    let rm = n % nt;
    let mut tasks: Vec<AnyTask> = Vec::new();
    let mut lo: usize = 0;
    let mut k: usize = 0;
    while k < nt
        invariant
            col@.len() == n, 1 <= nt, k <= nt, q == n / nt, rm == n % nt, tasks@.len() == k,
            lo == split_at(n as int, nt as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && tasks@[t].col@ == col@ && tasks@[t].d == d
                && tasks@[t].below == below
                && tasks@[t].lo == split_at(n as int, nt as int, t) && tasks@[t].hi == split_at(n as int, nt as int, t + 1),
        decreases nt - k,
    {
        proof { lemma_split(n as int, nt as int, k as int); }
        let hi = lo + q + if k < rm { 1 } else { 0 };
        tasks.push(AnyTask { col, lo, hi, d, below });
        lo = hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let mut t: usize = 0;
    proof { lemma_split(n as int, nt as int, 0); }
    while t < nt
        invariant
            t <= nt, outs@.len() == nt, tasks0.len() == nt, col@.len() == n, 1 <= nt,
            forall|u: int| 0 <= u < nt ==> (#[trigger] tasks0[u]).post(outs@[u]) && tasks0[u].col@ == col@ && tasks0[u].d == d
                && tasks0[u].below == below
                && tasks0[u].lo == split_at(n as int, nt as int, u) && tasks0[u].hi == split_at(n as int, nt as int, u + 1),
            none_pass(col@, 0, split_at(n as int, nt as int, t as int), d, below),
        decreases nt - t,
    {
        if outs[t] {
            return Ok(true);
        }
        proof {
            lemma_split(n as int, nt as int, t as int);
            assert(tasks0[t as int].post(outs@[t as int]));
            let (a, b) = (split_at(n as int, nt as int, t as int), split_at(n as int, nt as int, t + 1));
            assert forall|i: int| 0 <= i < b implies !#[trigger] passes(col@, i, d, below) by {
                if i >= a {
                    assert(none_pass(col@, a, b, d, below));
                }
            }
        }
        t = t + 1;
    }
    proof {
        lemma_split(n as int, nt as int, (nt - 1) as int);
    }
    Ok(false)
}

/// Whether some bit of the words is set; `false` proves every bit clear.
pub fn any_bit(words: &Vec<u64>) -> (r: bool)
    ensures !r ==> forall|u: int| 0 <= u < 64 * words@.len() ==> !#[trigger] word_bit(words@, u),
{
    let n = words.len();
    let mut w: usize = 0;
    while w < n
        invariant n == words@.len(), w <= n, forall|v: int| 0 <= v < w ==> #[trigger] words@[v] == 0u64,
        decreases n - w,
    {
        if words[w] != 0 {
            return true;
        }
        w = w + 1;
    }
    proof {
        assert forall|u: int| 0 <= u < 64 * words@.len() implies !#[trigger] word_bit(words@, u) by {
            assert(words@[u / 64] == 0u64);
            lemma_bit_zero((u % 64) as u64);
        }
    }
    false
}

} // verus!
