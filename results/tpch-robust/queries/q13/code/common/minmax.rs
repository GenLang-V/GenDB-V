//! The least and the greatest value of an `i64` column, over row ranges in parallel (`MinMaxTask`, one per range).
use vstd::prelude::*;
use crate::gendb_entry::parallel::WorkerTask;

verus! {

/// Every value of `col[lo..hi]` lies in `mn ..= mx`.
pub open spec fn bounds_ok(col: Seq<i64>, lo: int, hi: int, mn: i64, mx: i64) -> bool {
    forall|i: int| lo <= i < hi ==> mn <= #[trigger] col[i] <= mx
}

/// The least and greatest value of `col[lo..hi]` (`(i64::MAX, i64::MIN)` for an empty range).
pub fn min_max(col: &[i64], lo: usize, hi: usize) -> (r: (i64, i64))
    requires lo <= hi <= col@.len(),
    ensures bounds_ok(col@, lo as int, hi as int, r.0, r.1),
    no_unwind
{
    let mut mn = i64::MAX;
    let mut mx = i64::MIN;
    let mut i = lo;
    while i < hi
        invariant lo <= i <= hi <= col@.len(), bounds_ok(col@, lo as int, i as int, mn, mx),
        decreases hi - i,
    {
        let v = col[i];
        if v < mn {
            mn = v;
        }
        if v > mx {
            mx = v;
        }
        i = i + 1;
    }
    (mn, mx)
}

/// One range `lo..hi` of the column.
pub struct MinMaxTask {
    pub col: &'static [i64],
    pub lo: usize,
    pub hi: usize,
}

/// The bounds of a range.
pub struct MinMaxOut {
    pub mn: i64,
    pub mx: i64,
}

impl WorkerTask for MinMaxTask {
    type Output = MinMaxOut;

    open spec fn pre(&self) -> bool {
        self.lo <= self.hi <= self.col@.len()
    }

    open spec fn post(&self, out: MinMaxOut) -> bool {
        bounds_ok(self.col@, self.lo as int, self.hi as int, out.mn, out.mx)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: MinMaxOut) {
        let (mn, mx) = min_max(self.col, self.lo, self.hi);
        MinMaxOut { mn, mx }
    }
}

} // verus!
