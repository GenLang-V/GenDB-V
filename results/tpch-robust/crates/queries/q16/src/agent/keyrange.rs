//! The least and greatest value of a key column, and a seed from a digest of all its keys (`int_map::digest_key`),
//! by parallel tasks over row ranges.
use vstd::prelude::*;
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask, MAX_WORKERS};
use crate::agent::common::split::*;
use crate::agent::common::int_map::{digest_key, digest_add, digest_seed};

verus! {

/// One range of rows.
pub struct RangeTask {
    pub lo: usize,
    pub hi: usize,
    pub keys: &'static [i64],
}

impl WorkerTask for RangeTask {
    type Output = (i64, i64);

    open spec fn pre(&self) -> bool {
        self.lo < self.hi <= self.keys@.len()
    }

    open spec fn post(&self, out: (i64, i64)) -> bool {
        forall|x: int| self.lo <= x < self.hi ==> out.0 <= #[trigger] self.keys@[x] <= out.1
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (i64, i64)) {
        let RangeTask { lo, hi, keys } = self;
        let mut kmin = keys[lo];
        let mut kmax = keys[lo];
        let mut a = lo;
        while a < hi
            invariant
                lo <= a <= hi, hi <= keys@.len(), kmin <= keys@[lo as int] <= kmax,
                forall|x: int| lo <= x < a ==> kmin <= #[trigger] keys@[x] <= kmax,
            decreases hi - a,
        {
            let k = keys[a];
            if k < kmin { kmin = k; }
            if k > kmax { kmax = k; }
            a = a + 1;
        }
        (kmin, kmax)
    }
}

/// The least and greatest key (at least one key).
pub fn key_range(keys: &'static [i64], workers: usize, dispatch: &mut Dispatch) -> (r: (i64, i64))
    requires keys@.len() >= 1, 1 <= workers <= MAX_WORKERS,
    ensures r.0 <= r.1, forall|x: int| 0 <= x < keys@.len() ==> r.0 <= #[trigger] keys@[x] <= r.1,
{
    let n = keys.len();
    let rs = split_ranges(n, workers);
    let mut tasks: Vec<RangeTask> = Vec::new();
    let mut t: usize = 0;
    while t < rs.len()
        invariant
            covers(rs@, n as int), n == keys@.len(), t <= rs@.len(), tasks@.len() == t,
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).lo == rs@[j].0 && tasks@[j].hi == rs@[j].1
                && tasks@[j].keys == keys && tasks@[j].pre(),
        decreases rs@.len() - t,
    {
        proof { lemma_in_bounds(rs@, n as int, t as int); }
        tasks.push(RangeTask { lo: rs[t].0, hi: rs[t].1, keys });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return (i64::MIN, i64::MAX); },
    };
    proof { assert(tv[0].post(outs@[0])); assert(keys@[rs@[0].0 as int] == keys@[tv[0].lo as int]); }
    let mut kmin = outs[0].0;
    let mut kmax = outs[0].1;
    let mut t: usize = 1;
    while t < outs.len()
        invariant
            covers(rs@, n as int), n == keys@.len(), 1 <= t <= outs@.len(), outs@.len() == rs@.len(), tv.len() == rs@.len(),
            forall|j: int| 0 <= j < tv.len() ==> (#[trigger] tv[j]).lo == rs@[j].0 && tv[j].hi == rs@[j].1 && tv[j].keys == keys
                && tv[j].post(outs@[j]),
            kmin <= kmax,
            forall|x: int| 0 <= x < rs@[t - 1].1 ==> kmin <= #[trigger] keys@[x] <= kmax,
        decreases outs@.len() - t,
    {
        proof {
            assert(tv[t as int].post(outs@[t as int]));
            assert(rs@[t - 1].1 == rs@[t as int].0);
            assert(rs@[t as int].0 < rs@[t as int].1);
            assert(outs@[t as int].0 <= keys@[rs@[t as int].0 as int] <= outs@[t as int].1);
        }
        if outs[t].0 < kmin { kmin = outs[t].0; }
        if outs[t].1 > kmax { kmax = outs[t].1; }
        t = t + 1;
    }
    proof { assert(rs@[rs@.len() - 1].1 == n); }
    (kmin, kmax)
}

/// The digest of one range of keys.
pub struct SeedTask {
    pub lo: usize,
    pub hi: usize,
    pub keys: &'static [i64],
}

impl WorkerTask for SeedTask {
    type Output = (u64, u64);

    open spec fn pre(&self) -> bool {
        self.lo < self.hi <= self.keys@.len()
    }

    open spec fn post(&self, out: (u64, u64)) -> bool {
        true
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (u64, u64)) {
        let SeedTask { lo, hi, keys } = self;
        let mut dg: (u64, u64) = (0, 0);
        let mut a = lo;
        while a < hi
            invariant lo <= a <= hi, hi <= keys@.len(),
            decreases hi - a,
        {
            dg = digest_add(dg, digest_key(keys[a]));
            a = a + 1;
        }
        dg
    }
}

/// A seed for hashing the keys: it depends on every key (at least one key).
pub fn key_seed(keys: &'static [i64], workers: usize, dispatch: &mut Dispatch) -> (r: u64)
    requires keys@.len() >= 1, 1 <= workers <= MAX_WORKERS,
{
    let n = keys.len();
    let rs = split_ranges(n, workers);
    let mut tasks: Vec<SeedTask> = Vec::new();
    let mut t: usize = 0;
    while t < rs.len()
        invariant
            covers(rs@, n as int), n == keys@.len(), t <= rs@.len(), tasks@.len() == t,
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).pre(),
        decreases rs@.len() - t,
    {
        proof { lemma_in_bounds(rs@, n as int, t as int); }
        tasks.push(SeedTask { lo: rs[t].0, hi: rs[t].1, keys });
        t = t + 1;
    }
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return 0; },
    };
    let mut dg: (u64, u64) = (0, 0);
    let mut t: usize = 0;
    while t < outs.len()
        invariant t <= outs@.len(),
        decreases outs@.len() - t,
    {
        dg = digest_add(dg, outs[t]);
        t = t + 1;
    }
    digest_seed(dg)
}

} // verus!
