//! The customer scan: one task per customer range `[clo, chi)` computes the group id of every row (`codes_ok`:
//! the two-ASCII-byte table `codes::fast_code`, else the general prefix `codes::gen_code`), the AVG population's
//! count and balance sum over the range (`avg_part_ok`), and the count, least and greatest key of the rows whose
//! code hits (statistics that choose the slot map; no proof relies on them).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::parallel::WorkerTask;
use crate::gendb_entry::stores::StoresView;
use crate::agent::common::rsum::*;
use crate::agent::tables::*;
use crate::agent::normal::*;
use crate::agent::cols::*;
use crate::agent::codes::*;

verus! {

/// Group ids of rows `[lo, hi)`, entry `r - lo` for row `r`.
pub open spec fn codes_ok(codes: Seq<u8>, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int) -> bool {
    &&& codes.len() == hi - lo
    &&& forall|r: int| lo <= r < hi ==> #[trigger] codes[r - lo] == gid(sv, ps, r)
}

/// Bounds of a partial AVG count and sum over `m` rows (every balance below `10^15`).
pub open spec fn avg_bounds(sum: int, cnt: int, m: int) -> bool {
    0 <= cnt <= m && 0 <= sum <= 999_999_999_999_999 * cnt
}

/// The AVG population's count and sum over rows `[lo, hi)`.
pub open spec fn avg_part_ok(sum: int, cnt: int, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int) -> bool {
    &&& avg_bounds(sum, cnt, hi - lo)
    &&& sum == range_sum(lo, hi, avg_sum_term(sv, ps)) && cnt == range_sum(lo, hi, avg_cnt_term(sv, ps))
}

/// One customer-scan task.
pub struct ScanTask {
    pub c: Cols,
    pub lut: Arc<Vec<u8>>,
    pub texts: Texts7,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
    pub clo: usize,
    pub chi: usize,
}

/// The output of a customer-scan task.
pub struct ScanOut {
    pub codes: Vec<u8>,
    pub sum: i128,
    pub cnt: u64,
    /// Rows whose code hits, and their least and greatest key (`kmin > kmax` when none).
    pub nhit: u64,
    pub kmin: i64,
    pub kmax: i64,
}

impl WorkerTask for ScanTask {
    type Output = ScanOut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& lut_ok((*self.lut)@, self.ps@)
        &&& texts_ok(self.texts, self.ps@)
        &&& self.clo <= self.chi <= self.c.nc
    }

    open spec fn post(&self, out: ScanOut) -> bool {
        &&& codes_ok(out.codes@, self.sv@, self.ps@, self.clo as int, self.chi as int)
        &&& avg_part_ok(out.sum as int, out.cnt as int, self.sv@, self.ps@, self.clo as int, self.chi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.clo as u64, self.chi as u64)
    }

    fn run(self) -> (out: ScanOut) {
        let ScanTask { c, lut, texts, sv, ps, clo, chi } = self;
        let ghost (sv, ps) = (sv@, ps@);
        let lut: &Vec<u8> = &*lut;
        let mut codes: Vec<u8> = Vec::with_capacity(chi - clo);
        let mut sum: i128 = 0;
        let mut cnt: u64 = 0;
        let mut nhit: u64 = 0;
        let mut kmin: i64 = i64::MAX;
        let mut kmax: i64 = i64::MIN;
        let mut i = clo;
        while i < chi
            invariant
                clo <= i <= chi, chi <= c.nc, cols_ok(c, sv), lut_ok(lut@, ps), texts_ok(texts, ps),
                codes@.len() == i - clo, nhit <= i - clo,
                forall|r: int| clo <= r < i ==> #[trigger] codes@[r - clo] == gid(sv, ps, r),
                avg_part_ok(sum as int, cnt as int, sv, ps, clo as int, i as int),
            decreases chi - i,
        {
            let f = fast_code(&c, lut, i, Ghost(sv), Ghost(ps));
            let g = if f == SLOW { gen_code(&c, &texts, i, Ghost(sv), Ghost(ps)) } else { f };
            let ghost before = codes@;
            codes.push(g);
            proof {
                lemma_grp(ps, code_of(sv, i as int));
                assert(num15(bal(sv)[i as int]));
                assert forall|r: int| clo <= r < i + 1 implies #[trigger] codes@[r - clo] == gid(sv, ps, r) by {
                    if r < i { assert(codes@[r - clo] == before[r - clo]); }
                }
            }
            if g < NONE {
                let k = c.cck[i];
                nhit = nhit + 1;
                if k < kmin { kmin = k; }
                if k > kmax { kmax = k; }
                let v = c.bal[i];
                if v > 0 {
                    proof {
                        assert(sum as int + v as int <= 999_999_999_999_999 * (cnt as int + 1)) by (nonlinear_arith)
                            requires sum as int <= 999_999_999_999_999 * (cnt as int), v < 1_000_000_000_000_000;
                        assert(999_999_999_999_999 * (cnt as int + 1) < 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff)
                            by (nonlinear_arith) requires cnt as int + 1 <= 0x2000_0000_0000_0000;
                    }
                    sum = sum + v;
                    cnt = cnt + 1;
                }
            }
            proof {
                lemma_range_sum_step(clo as int, i as int, avg_sum_term(sv, ps));
                lemma_range_sum_step(clo as int, i as int, avg_cnt_term(sv, ps));
            }
            i = i + 1;
        }
        ScanOut { codes, sum, cnt, nhit, kmin, kmax }
    }
}

} // verus!
