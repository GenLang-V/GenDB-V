//! The customer rows of the selected orders: their customer keys in a key directory (`common::keydir`, at most 100
//! entries), copied into every task; a task probes it with every customer row of its range and records, for the
//! directory entry of each key it meets, that row (`found[e] = row + 1`; 0: not met). The customer key is a primary
//! key and every order's customer exists (FOREIGN KEY), so exactly one row of all ranges is met per key.
use vstd::prelude::*;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask, fork_join};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::common::keydir::*;
use crate::agent::aggjoin::ranges_cover;
use crate::agent::split::*;
use crate::agent::probe::build_dir;
use crate::agent::tables::has_key;

verus! {

/// Find the rows of `lo..hi` holding the directory's keys.
pub struct CustTask {
    pub ckey: &'static [i64],
    pub lo: usize,
    pub hi: usize,
    pub sk: Vec<i64>,
    pub m: usize,
    pub dir: KeyDir,
    pub filter: KeyFilter,
    pub found: Vec<usize>,
}

/// After rows `lo..a`: an entry's mark is 1 + a row of the range holding its key, and an unmarked last entry of a
/// key has no such row.
pub open spec fn found_ok(ckey: Seq<i64>, sk: Seq<i64>, m: int, found: Seq<usize>, lo: int, a: int) -> bool {
    &&& found.len() == m
    &&& forall|e: int| 0 <= e < m && #[trigger] found[e] > 0 ==> lo <= found[e] - 1 < a && ckey[found[e] - 1] == sk[e]
    &&& forall|e: int, x: int| 0 <= e < m && found[e] == 0 && e == last_key(sk, sk[e], m) && lo <= x < a
            ==> #[trigger] ckey[x] != #[trigger] sk[e]
}

pub open spec fn cust_pre(c: CustTask) -> bool {
    &&& c.lo <= c.hi <= c.ckey@.len()
    &&& c.m <= c.sk@.len()
    &&& dir_ok(c.dir, c.sk@, c.m as int)
    &&& filter_ok(c.filter, c.sk@, c.m as int)
    &&& c.found@.len() == c.m
    &&& forall|e: int| 0 <= e < c.m ==> #[trigger] c.found@[e] == 0
}

impl WorkerTask for CustTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool { cust_pre(*self) }

    open spec fn post(&self, out: Vec<usize>) -> bool {
        found_ok(self.ckey@, self.sk@, self.m as int, out@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<usize>) {
        let ckey = self.ckey;
        let (lo, hi, m) = (self.lo, self.hi, self.m);
        let sk = self.sk;
        let dir = self.dir;
        let filter = self.filter;
        let mut found = self.found;
        let mut a = lo;
        while a < hi
            invariant
                lo <= a <= hi, hi <= ckey@.len(), lo == self.lo, hi == self.hi, m == self.m, ckey@ == self.ckey@, sk@ == self.sk@,
                m <= sk@.len(), dir_ok(dir, sk@, m as int), filter_ok(filter, sk@, m as int),
                found_ok(ckey@, sk@, m as int, found@, lo as int, a as int),
            decreases hi - a,
        {
            let k = ckey[a];
            let e = if filter.may_hold(Ghost(sk@), Ghost(m as int), k) { dir.lookup(&sk, m, k) } else { m };
            proof { lemma_last_key(sk@, k, m as int); }
            let ghost f0 = found@;
            if e < m {
                found[e] = a + 1;
            }
            proof {
                assert forall|e2: int| 0 <= e2 < m && #[trigger] found@[e2] > 0 implies lo <= found@[e2] - 1 < a + 1 && ckey@[found@[e2] - 1] == sk@[e2] by {
                    if e2 != e as int { assert(found@[e2] == f0[e2]); }
                }
                assert forall|e2: int, x: int| 0 <= e2 < m && found@[e2] == 0 && e2 == last_key(sk@, sk@[e2], m as int) && lo <= x < a + 1
                    implies #[trigger] ckey@[x] != #[trigger] sk@[e2] by {
                    if e2 != e as int { assert(found@[e2] == f0[e2]); }
                    if x == a && ckey@[x] == sk@[e2] {
                        // the lookup of this key found entry e2
                        assert(last_key(sk@, k, m as int) == e2);
                        assert(e2 >= 0);
                    }
                }
            }
            a = a + 1;
        }
        found
    }
}

/// The customer rows of the orders' customer keys `sk[0..m]`: `rows[i]` holds `sk[i]`.
pub fn find_customers(ckey: &'static [i64], sk: &Vec<i64>, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Vec<usize>, WorkerFailure>)
    requires
        1 <= workers <= MAX_WORKERS,
        forall|i: int| 0 <= i < sk@.len() ==> has_key(ckey@, #[trigger] sk@[i]),
    ensures
        r matches Ok(rows) ==> rows@.len() == sk@.len()
            && forall|i: int| 0 <= i < sk@.len() ==> (#[trigger] rows@[i] as int) < ckey@.len() && ckey@[rows@[i] as int] == sk@[i],
{
    let m = sk.len();
    let nc = ckey.len();
    let dir = build_dir(sk, m);
    let filter = KeyFilter::build(sk, m, filter_count(m));
    let nt = task_count(nc, workers, MIN_SCAN_ROWS);
    let ranges = split_ranges(nc, nt);
    let ghost rs = ranges_view(ranges@);
    let mut tasks: Vec<CustTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, nt == ranges@.len(), nt <= MAX_WORKERS, ranges_cover(rs, nc as int), rs == ranges_view(ranges@),
            m == sk@.len(), dir_ok(dir, sk@, m as int), filter_ok(filter, sk@, m as int), nc == ckey@.len(),
            tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> cust_pre(#[trigger] tasks@[u]) && tasks@[u].lo as int == rs[u].0
                && tasks@[u].hi as int == rs[u].1 && tasks@[u].sk@ == sk@ && tasks@[u].m == m && tasks@[u].ckey == ckey,
        decreases nt - t,
    {
        let (lo, hi) = ranges[t];
        proof { lemma_range_bounds(rs, nc as int, t as int); }
        let found = vec![0usize; m];
        let d = dir.copy();
        tasks.push(CustTask { ckey, lo, hi, sk: copy_i64s(sk), m, dir: d, filter: filter.copy(), found });
        t = t + 1;
    }
    let ghost specs = tasks@;
    let outs = fork_join(dispatch, tasks)?;
    // every key's row is met by the task whose range holds it
    let mut rows: Vec<usize> = Vec::with_capacity(m);
    let mut i: usize = 0;
    while i < m
        invariant
            i <= m, m == sk@.len(), dir_ok(dir, sk@, m as int), nc == ckey@.len(), outs@.len() == nt, specs.len() == nt,
            ranges_cover(rs, nc as int), rs.len() == nt,
            forall|u: int| 0 <= u < nt ==> #[trigger] specs[u].post(outs@[u]),
            forall|u: int| 0 <= u < nt ==> (#[trigger] specs[u]).lo as int == rs[u].0 && specs[u].hi as int == rs[u].1
                && specs[u].sk@ == sk@ && specs[u].m == m && specs[u].ckey == ckey,
            forall|j: int| 0 <= j < sk@.len() ==> has_key(ckey@, #[trigger] sk@[j]),
            rows@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] rows@[j] as int) < nc && ckey@[rows@[j] as int] == sk@[j],
        decreases m - i,
    {
        let e = dir.lookup(sk, m, sk[i]);
        proof {
            lemma_last_key(sk@, sk@[i as int], m as int);
            assert(last_key(sk@, sk@[i as int], m as int) >= i);
        }
        let mut a: usize = 0;
        let mut u: usize = 0;
        while u < nt && a == 0
            invariant
                u <= nt, outs@.len() == nt, specs.len() == nt, e < m, m == sk@.len(), sk@[e as int] == sk@[i as int],
                a > 0 ==> (a - 1) < nc && ckey@[a - 1] == sk@[i as int],
                a == 0 ==> forall|u2: int, x: int| #![trigger rs[u2], ckey@[x]] 0 <= u2 < u && rs[u2].0 <= x < rs[u2].1 ==> ckey@[x] != sk@[i as int],
                forall|u2: int| 0 <= u2 < nt ==> #[trigger] specs[u2].post(outs@[u2]),
                forall|u2: int| 0 <= u2 < nt ==> (#[trigger] specs[u2]).lo as int == rs[u2].0 && specs[u2].hi as int == rs[u2].1
                    && specs[u2].sk@ == sk@ && specs[u2].m == m && specs[u2].ckey == ckey,
                e as int == last_key(sk@, sk@[i as int], m as int), nc == ckey@.len(), ranges_cover(rs, nc as int), rs.len() == nt,
            decreases nt - u,
        {
            proof {
                assert(specs[u as int].post(outs@[u as int]));
                lemma_range_bounds(rs, nc as int, u as int);
                assert(found_ok(ckey@, sk@, m as int, outs@[u as int]@, rs[u as int].0, rs[u as int].1));
                assert(last_key(sk@, sk@[e as int], m as int) == e as int);
            }
            let f = outs[u][e];
            a = f;
            u = u + 1;
        }
        if a == 0 {
            proof {
                // impossible: the key's customer row lies in some range
                let x = choose|x: int| 0 <= x < ckey@.len() && ckey@[x] == sk@[i as int];
                let w = crate::agent::aggjoin::lemma_ranges_find(rs, nc as int, x);
                assert(rs[w].0 <= x < rs[w].1);
                assert(ckey@[x] == sk@[i as int]);
                assert(false);
            }
            return Ok(rows);
        }
        rows.push(a - 1);
        i = i + 1;
    }
    Ok(rows)
}

} // verus!
