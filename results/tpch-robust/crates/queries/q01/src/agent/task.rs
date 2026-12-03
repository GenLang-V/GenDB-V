//! The scan of one row range as a `fork_join` task (`ScanTask`). The task's group table holds at most `cap` slots,
//! so it stays in the cache whatever the number of groups: a full table (and the last one) is split by key
//! partition into one run per partition (`flow::flush`) and emptied in place. A full table whose keys repeat (at
//! least two rows per slot) aggregates well: its cap doubles instead. The task ends with, per partition, the
//! runs of consecutive row segments covering its range (`flow::seg_ok`), or at a row whose products leave the mode's
//! domain.
use vstd::prelude::*;
use crate::link::expr::fits_i128;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::normal::*;
use crate::agent::columns::*;
use crate::agent::scan::*;
use crate::agent::table::*;
use crate::agent::merge::*;
use crate::agent::part::*;
use crate::agent::flow::*;

verus! {

/// First row of task `t` (`chunk = n / ntasks` rows per task).
pub open spec fn task_lo(t: int, chunk: int) -> int {
    t * chunk
}

/// End of task `t`'s rows: the next task's first row; the last task ends at `n`.
pub open spec fn task_hi(t: int, chunk: int, ntasks: int, n: int) -> int {
    if t + 1 == ntasks { n } else { (t + 1) * chunk }
}

/// The task ranges are ordered and inside `[0, n]`.
pub proof fn lemma_task_range(t: int, chunk: int, ntasks: int, n: int)
    requires 0 <= t < ntasks, ntasks >= 1, chunk == n / ntasks, n >= 0,
    ensures 0 <= task_lo(t, chunk) <= task_hi(t, chunk, ntasks, n) <= n,
{
    assert(chunk * ntasks <= n) by (nonlinear_arith) requires chunk == n / ntasks, ntasks >= 1, n >= 0;
    assert(0 <= chunk) by (nonlinear_arith) requires chunk == n / ntasks, ntasks >= 1, n >= 0;
    assert(t * chunk <= (t + 1) * chunk) by (nonlinear_arith) requires chunk >= 0, t >= 0;
    assert((t + 1) * chunk <= ntasks * chunk) by (nonlinear_arith) requires chunk >= 0, t + 1 <= ntasks;
    assert(ntasks * chunk == chunk * ntasks) by (nonlinear_arith);
    if t + 1 < ntasks {
        assert(task_hi(t, chunk, ntasks, n) == (t + 1) * chunk);
    }
    assert(0 <= t * chunk) by (nonlinear_arith) requires chunk >= 0, t >= 0;
}


/// Scan of rows `[lo, hi)`.
pub struct ScanTask {
    pub c: Cols,
    pub lo: usize,
    pub hi: usize,
    pub limit: i32,
    pub pd: Ghost<int>,
    /// Accumulator mode (`accum`): small (fast) or exact.
    pub small: bool,
    /// Most slots of the task's table.
    pub cap: usize,
    /// The splitter rows, their key copies and the number of partitions.
    pub pf: Ghost<Seq<usize>>,
    pub spl: Groups,
    pub np: u64,
}

/// A task's runs (per partition, over the segments `bnd`) and where its scan stopped.
pub struct ScanOut {
    pub stop: Stop,
    pub at: usize,
    pub bnd: Vec<usize>,
    pub parts: Vec<Vec<Groups>>,
}

/// A scan's result: the runs of every partition over `[lo, hi)` when it is done, otherwise the reason it stopped at
/// `at`.
pub open spec fn scan_post(c: Cols, lo: usize, hi: usize, pd: int, small: bool, pf: Seq<usize>, np: u64, out: ScanOut) -> bool {
    &&& lo <= out.at <= hi
    &&& out.stop != Stop::Full
    &&& out.stop == Stop::NeedExact ==> out.at < hi && small
    &&& out.stop == Stop::Done ==> out.at == hi && out.parts@.len() == np
            && forall|q: int| 0 <= q < np ==> seg_ok(pd, c, lo as int, hi as int, out.bnd@, (#[trigger] out.parts@[q])@, pf, q as u64, small)
    &&& out.stop == Stop::RowOverflow ==> out.at < hi && q1_qual(pd, crow(c, out.at as int)) && !fits_i128(charge(crow(c, out.at as int)))
}

impl WorkerTask for ScanTask {
    type Output = ScanOut;

    open spec fn pre(&self) -> bool {
        &&& cols_wf(self.c)
        &&& self.lo <= self.hi <= self.c.n
        &&& self.limit as int == self.pd@ + 10957
        &&& spl_ok(self.c, self.pf@, self.spl)
        &&& self.np == pnum(self.pf@)
    }

    open spec fn post(&self, out: ScanOut) -> bool {
        scan_post(self.c, self.lo, self.hi, self.pd@, self.small, self.pf@, self.np, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: ScanOut) {
        let ScanTask { c, lo, hi, limit, pd, small, cap, pf, spl, np } = self;
        scan_range(c, lo, hi, limit, pd, small, cap, pf, &spl, np)
    }
}

/// Scans rows `[lo, hi)` in segments of at most `cap` new groups each, flushing every segment's table as runs.
fn scan_range(c: Cols, lo: usize, hi: usize, limit: i32, pd: Ghost<int>, small: bool, cap: usize, pf: Ghost<Seq<usize>>,
    spl: &Groups, np: u64) -> (out: ScanOut)
    requires
        cols_wf(c),
        lo <= hi <= c.n,
        limit as int == pd@ + 10957,
        spl_ok(c, pf@, *spl),
        np == pnum(pf@),
    ensures
        scan_post(c, lo, hi, pd@, small, pf@, np, out),
{
    let mut table = new_table();
    let mut parts: Vec<Vec<Groups>> = Vec::new();
    let mut p: u64 = 0;
    while p < np
        invariant
            p <= np, parts@.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] parts@[q])@.len() == 0,
        decreases np - p,
    {
        parts.push(Vec::new());
        p = p + 1;
    }
    let mut bnd: Vec<usize> = Vec::new();
    bnd.push(lo);
    let mut seg = lo;
    let mut cur = lo;
    let mut cap = cap;
    proof {
        assert forall|q: int| 0 <= q < np implies seg_ok(pd@, c, lo as int, lo as int, bnd@, (#[trigger] parts@[q])@, pf@, q as u64, small) by {
            assert(parts@[q]@.len() == 0);
        }
        lemma_empty_tab(pd@, c, lo as int, table, small);
    }
    loop
        invariant
            cols_wf(c), lo <= seg <= cur <= hi <= c.n, limit as int == pd@ + 10957,
            spl_ok(c, pf@, *spl), np == pnum(pf@), lo <= hi,
            tab_ok(pd@, c, seg as int, cur as int, table, small),
            parts@.len() == np,
            forall|q: int| 0 <= q < np ==> seg_ok(pd@, c, lo as int, seg as int, bnd@, (#[trigger] parts@[q])@, pf@, q as u64, small),
        decreases hi - cur,
    {
        let (stop, at) = scan_rows(&c, seg, cur, hi, limit, pd, small, cap, &mut table);
        match stop {
            Stop::Full => {
                if repeats(&table) && cap <= CAP_GROW_MAX {
                    // Keys repeat within the segment: the table aggregates, so it may grow.
                    cap = cap * 2;
                    cur = at;
                } else {
                    flush(&c, lo, seg, at, pd, Ghost(small), pf, np, spl, &mut table, &mut bnd, &mut parts);
                    seg = at;
                    cur = at;
                    proof {
                        lemma_empty_tab(pd@, c, seg as int, table, small);
                    }
                }
            },
            Stop::Done => {
                flush(&c, lo, seg, hi, pd, Ghost(small), pf, np, spl, &mut table, &mut bnd, &mut parts);
                return ScanOut { stop: Stop::Done, at: hi, bnd, parts };
            },
            _ => {
                return ScanOut { stop, at, bnd, parts };
            },
        }
    }
}

/// Largest slot cap a table grows to.
pub const CAP_GROW_MAX: usize = 0x100_0000;

/// The table's slots hold at least two rows each on average: its keys repeat.
fn repeats(t: &Table) -> (r: bool) {
    let ns = t.g.slots.len();
    let mut tot: u64 = 0;
    let mut s: usize = 0;
    while s < ns
        invariant ns == t.g.slots@.len(), s <= ns,
        decreases ns - s,
    {
        let k = t.g.slots[s].cnt;
        tot = if tot > u64::MAX - k { u64::MAX } else { tot + k };
        s = s + 1;
    }
    tot / 2 >= ns as u64
}

} // verus!
