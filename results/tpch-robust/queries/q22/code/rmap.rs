//! The ranked slot map's build (`slots`, `rank`): its bit set has the bits of the candidate keys (code hits,
//! balance above the threshold), offsets from `base`. No proof relies on which bits are set: a key whose bit is
//! clear has no slot and is decided by a scan (`count`), so the bits decide the time only.
//! - `RListTask`, one per customer range `[clo, chi)`: the candidate keys' offsets, split by range of `2^qs`
//!   offsets (each offset kept relative to its range's start).
//! - `FTask`, one per range `q`: the `nwq` words of range `q` from every list.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::common::slice_marks::key_offset;

verus! {

/// One task of the offset lists.
pub struct RListTask {
    pub keys: &'static [i64],
    pub codes: Arc<Vec<Vec<u8>>>,
    pub t: usize,
    pub bal: &'static [i128],
    pub clo: usize,
    pub chi: usize,
    pub thr: i128,
    pub base: i64,
    pub nbits: u64,
    pub qs: u64,
    pub nq: usize,
}

impl WorkerTask for RListTask {
    type Output = Vec<Vec<u32>>;

    open spec fn pre(&self) -> bool {
        &&& self.clo <= self.chi <= self.keys@.len()
        &&& self.chi <= self.bal@.len()
        &&& self.t < (*self.codes)@.len()
        &&& (*self.codes)@[self.t as int]@.len() == self.chi - self.clo
        &&& self.qs <= 32
    }

    open spec fn post(&self, out: Vec<Vec<u32>>) -> bool {
        out@.len() == self.nq
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.clo as u64, self.chi as u64)
    }

    fn run(self) -> (out: Vec<Vec<u32>>) {
        let nq = self.nq;
        let mut out: Vec<Vec<u32>> = Vec::with_capacity(nq);
        // room for about one candidate in eight rows per list (a ranked map has at most a quarter)
        let room = if nq > 0 { (self.chi - self.clo) / nq / 8 } else { 0 };
        let mut q: usize = 0;
        while q < nq
            invariant q <= nq, out@.len() == q,
            decreases nq - q,
        {
            out.push(Vec::with_capacity(room));
            q = q + 1;
        }
        let codes = &self.codes[self.t];
        let mut i = self.clo;
        while i < self.chi
            invariant
                self.clo <= i <= self.chi, out@.len() == nq, nq == self.nq, self.pre(),
                codes@ == (*self.codes)@[self.t as int]@,
            decreases self.chi - i,
        {
            if codes[i - self.clo] < 7 && self.bal[i] > self.thr {
                if let Some(d) = key_offset(self.keys[i], self.base, self.nbits) {
                    proof {
                        vstd::arithmetic::power2::lemma_pow2_pos(self.qs as nat);
                        vstd::arithmetic::power2::lemma2_to64();
                        if self.qs < 32 {
                            vstd::arithmetic::power2::lemma_pow2_strictly_increases(self.qs as nat, 32);
                        }
                        assert(1 * vstd::arithmetic::power2::pow2(self.qs as nat) <= u64::MAX);
                        vstd::bits::lemma_u64_shl_is_mul(1, self.qs);
                    }
                    let qq = d >> self.qs;
                    let o = d & ((1u64 << self.qs) - 1);
                    if qq < nq as u64 {
                        out[qq as usize].push(o as u32);
                    }
                }
            }
            i = i + 1;
        }
        out
    }
}

/// One task of the bit set: the words of range `q`.
pub struct FTask {
    pub lists: Arc<Vec<Vec<Vec<u32>>>>,
    pub q: usize,
    pub nwq: usize,
}

impl WorkerTask for FTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        true
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        out@.len() == self.nwq
    }

    fn declared_rows(&self) -> (u64, u64) {
        let q = self.q as u64;
        (q, if q < u64::MAX { q + 1 } else { q })
    }

    fn run(self) -> (out: Vec<u64>) {
        let nwq = self.nwq;
        let mut words: Vec<u64> = vec![0u64; nwq];
        let lists = &*self.lists;
        let nt = lists.len();
        let mut t: usize = 0;
        while t < nt
            invariant t <= nt, nt == lists@.len(), words@.len() == nwq,
            decreases nt - t,
        {
            if self.q < lists[t].len() {
                let l = &lists[t][self.q];
                let n = l.len();
                let mut j: usize = 0;
                while j < n
                    invariant j <= n, n == l@.len(), words@.len() == nwq,
                    decreases n - j,
                {
                    let o = l[j];
                    let w = (o / 64) as usize;
                    if w < nwq {
                        words.set(w, words[w] | (1u64 << ((o % 64) as u64)));
                    }
                    j = j + 1;
                }
            }
            t = t + 1;
        }
        words
    }
}

} // verus!
