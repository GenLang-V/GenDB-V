//! Text key translation of `typed_key_join::x_keys` on worker tasks: the key values of one side (texts of a materialized
//! input, borrowed for the query's lifetime) are copied once into an owned byte buffer on the calling thread, then
//! worker tasks look every text up in the sorted dictionary of the typed column (binary search, `no_unwind`), each
//! over a range of the values. A text equal to no entry, and NULL, become `-1` (no key of the column's range).
//! Same result as the serial translation (`typed_key_join::xrel`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::text::lex_cmp;
use crate::agent::joins::from_block::{KCol, kc_dk, kc_offs, kc_bytes, kc_dict, kc_range};
use crate::agent::joins::typed_key_join::{XM, xrel, lemma_xrel_text};
use crate::agent::storage_access::base_tables::{dk_entry, dk_dict_wf, lemma_dk_order};
use crate::agent::storage_access::dictionary_search::{dk_split, dk_sign, lemma_below, lemma_above};
use crate::bridge::order::lemma_lex_cmp_antisym;
use crate::bridge::equality::lemma_lex_cmp_zero;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::joins::hash_join_keys::lemma_lex_skip;

verus! {

/// Values from which the translation runs on worker tasks.
pub const PX_MIN: usize = 0x1000;

/// Fewest values per task.
pub const PX_SEG: usize = 0x200;

pub open spec fn btext(buf: Seq<u8>, offs: Seq<usize>, j: int) -> Seq<u8> {
    buf.subrange(offs[j] as int, offs[j + 1] as int)
}

pub open spec fn bval(buf: Seq<u8>, offs: Seq<usize>, nul: Seq<bool>, j: int) -> Val {
    if nul[j] { Val::Null } else { Val::Text(btext(buf, offs, j)) }
}

pub open spec fn buf_wf(buf: Seq<u8>, offs: Seq<usize>, nul: Seq<bool>, n: int) -> bool {
    &&& offs.len() == n + 1
    &&& nul.len() == n
    &&& forall|j: int| 0 <= j < n ==> #[trigger] offs[j] <= offs[j + 1] <= buf.len()
}

pub fn kc_dict_of(pc: &KCol) -> (r: (&'static [u64], &'static [u8]))
    requires kc_dk(*pc),
    ensures r.0@ == kc_offs(*pc), r.1@ == kc_bytes(*pc),
{
    match pc {
        KCol::D8(_, o, b) => (*o, *b),
        KCol::D16(_, o, b) => (*o, *b),
        KCol::D32(_, o, b) => (*o, *b),
        _ => { proof { assert(false); } (&[], &[]) },
    }
}

pub fn bent_cmp(offs: &[u64], bytes: &[u8], d: usize, buf: &Vec<u8>, c0: usize, c1: usize, Ghost(no): Ghost<int>) -> (r: i8)
    requires
        dk_dict_wf(offs@, bytes@),
        bytes@.len() <= usize::MAX,
        no == offs@.len(),
        d + 1 < no,
        c0 <= c1 <= buf@.len(),
    ensures
        r as int == lex_cmp(dk_entry(offs@, bytes@, d as int), buf@.subrange(c0 as int, c1 as int)),
    no_unwind
{
    proof {
        assert(offs@[d as int] <= offs@[d + 1] <= bytes@.len());
    }
    let lo = offs[d] as usize;
    let hi = offs[d + 1] as usize;
    let ghost a = bytes@.subrange(lo as int, hi as int);
    let ghost c = buf@.subrange(c0 as int, c1 as int);
    let na = hi - lo;
    let nc = c1 - c0;
    let mut i: usize = 0;
    proof {
        assert(a == dk_entry(offs@, bytes@, d as int));
        assert(a.subrange(0, na as int) =~= a);
        assert(c.subrange(0, nc as int) =~= c);
    }
    // Equal 8-byte words first (as `hash_join_keys::cmp_ent`), then the bytes that differ.
    while na - i >= 8 && nc - i >= 8
        invariant
            lo <= hi <= bytes@.len(),
            na == hi - lo,
            c0 <= c1 <= buf@.len(),
            nc == c1 - c0,
            a == bytes@.subrange(lo as int, hi as int),
            a == dk_entry(offs@, bytes@, d as int),
            c == buf@.subrange(c0 as int, c1 as int),
            a.len() == na,
            c.len() == nc,
            i <= na,
            i <= nc,
            lex_cmp(a.subrange(i as int, na as int), c.subrange(i as int, nc as int)) == lex_cmp(a, c),
        decreases na - i,
    {
        let ia = lo + i;
        let ib = c0 + i;
        let x0 = bytes[ia]; let x1 = bytes[ia + 1]; let x2 = bytes[ia + 2]; let x3 = bytes[ia + 3];
        let x4 = bytes[ia + 4]; let x5 = bytes[ia + 5]; let x6 = bytes[ia + 6]; let x7 = bytes[ia + 7];
        let y0 = buf[ib]; let y1 = buf[ib + 1]; let y2 = buf[ib + 2]; let y3 = buf[ib + 3];
        let y4 = buf[ib + 4]; let y5 = buf[ib + 5]; let y6 = buf[ib + 6]; let y7 = buf[ib + 7];
        let wa: u64 = (x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
            | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64);
        let wb: u64 = (y0 as u64) | ((y1 as u64) << 8u64) | ((y2 as u64) << 16u64) | ((y3 as u64) << 24u64)
            | ((y4 as u64) << 32u64) | ((y5 as u64) << 40u64) | ((y6 as u64) << 48u64) | ((y7 as u64) << 56u64);
        if wa != wb {
            break;
        }
        proof {
            assert(x0 == y0 && x1 == y1 && x2 == y2 && x3 == y3 && x4 == y4 && x5 == y5 && x6 == y6 && x7 == y7) by (bit_vector)
                requires
                    wa == (x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                        | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64),
                    wb == (y0 as u64) | ((y1 as u64) << 8u64) | ((y2 as u64) << 16u64) | ((y3 as u64) << 24u64)
                        | ((y4 as u64) << 32u64) | ((y5 as u64) << 40u64) | ((y6 as u64) << 48u64) | ((y7 as u64) << 56u64),
                    wa == wb;
            let sa = a.subrange(i as int, na as int);
            let sc = c.subrange(i as int, nc as int);
            assert(sa[0] == x0 && sc[0] == y0);
            assert(sa[1] == x1 && sc[1] == y1);
            assert(sa[2] == x2 && sc[2] == y2);
            assert(sa[3] == x3 && sc[3] == y3);
            assert(sa[4] == x4 && sc[4] == y4);
            assert(sa[5] == x5 && sc[5] == y5);
            assert(sa[6] == x6 && sc[6] == y6);
            assert(sa[7] == x7 && sc[7] == y7);
            lemma_lex_skip(sa, sc, 8);
            assert(sa.subrange(8, sa.len() as int) =~= a.subrange(i + 8, na as int));
            assert(sc.subrange(8, sc.len() as int) =~= c.subrange(i + 8, nc as int));
        }
        i = i + 8;
    }
    while i < na && i < nc
        invariant
            lo <= hi <= bytes@.len(),
            na == hi - lo,
            c0 <= c1 <= buf@.len(),
            nc == c1 - c0,
            a == bytes@.subrange(lo as int, hi as int),
            a == dk_entry(offs@, bytes@, d as int),
            c == buf@.subrange(c0 as int, c1 as int),
            a.len() == na,
            c.len() == nc,
            i <= na,
            i <= nc,
            lex_cmp(a.subrange(i as int, na as int), c.subrange(i as int, nc as int)) == lex_cmp(a, c),
        decreases na - i,
    {
        let x = bytes[lo + i];
        let y = buf[c0 + i];
        let ghost sa = a.subrange(i as int, na as int);
        let ghost sc = c.subrange(i as int, nc as int);
        assert(sa[0] == x && sc[0] == y);
        if x < y {
            return -1;
        }
        if x > y {
            return 1;
        }
        assert(sa.drop_first() =~= a.subrange(i + 1, na as int));
        assert(sc.drop_first() =~= c.subrange(i + 1, nc as int));
        i = i + 1;
    }
    let ghost sa = a.subrange(i as int, na as int);
    let ghost sc = c.subrange(i as int, nc as int);
    if i == na {
        if i == nc {
            assert(sa.len() == 0 && sc.len() == 0);
            0
        } else {
            assert(sa.len() == 0 && sc.len() > 0);
            -1
        }
    } else {
        assert(sa.len() > 0 && sc.len() == 0);
        1
    }
}

/// `dictionary_search::dk_find` of bytes `[c0, c1)` of `buf` (`no_unwind`; `no` is the offsets' length).
pub fn bfind(offs: &[u64], bytes: &[u8], buf: &Vec<u8>, c0: usize, c1: usize, no: usize) -> (r: (usize, usize))
    requires
        dk_dict_wf(offs@, bytes@),
        bytes@.len() <= usize::MAX,
        no == offs@.len(),
        c0 <= c1 <= buf@.len(),
    ensures
        dk_split(offs@, bytes@, buf@.subrange(c0 as int, c1 as int), r.0 as int, r.1 as int),
    no_unwind
{
    let ghost c = buf@.subrange(c0 as int, c1 as int);
    let ne = no - 1;
    let mut lo: usize = 0;
    let mut hi: usize = ne;
    while lo < hi
        invariant
            dk_dict_wf(offs@, bytes@),
            bytes@.len() <= usize::MAX,
            no == offs@.len(),
            ne == no - 1,
            c0 <= c1 <= buf@.len(),
            c == buf@.subrange(c0 as int, c1 as int),
            lo <= hi <= ne,
            forall|e: int| 0 <= e < lo ==> #[trigger] lex_cmp(dk_entry(offs@, bytes@, e), c) < 0,
            forall|e: int| hi <= e < ne ==> #[trigger] lex_cmp(dk_entry(offs@, bytes@, e), c) >= 0,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let o = bent_cmp(offs, bytes, mid, buf, c0, c1, Ghost(no as int));
        if o < 0 {
            proof { lemma_below(offs@, bytes@, c, mid as int); }
            lo = mid + 1;
        } else {
            proof { lemma_above(offs@, bytes@, c, mid as int); }
            hi = mid;
        }
    }
    let lb = lo;
    let eq = if lb < ne { bent_cmp(offs, bytes, lb, buf, c0, c1, Ghost(no as int)) == 0 } else { false };
    let eh = if eq { lb + 1 } else { lb };
    proof {
        assert forall|e: int| 0 <= e < offs@.len() - 1 implies
            #[trigger] lex_cmp(dk_entry(offs@, bytes@, e), c) == dk_sign(lb as int, eh as int, e) by {
            let ee = dk_entry(offs@, bytes@, e);
            lemma_lex_cmp_zero(ee, c);
            if e >= lb {
                let el = dk_entry(offs@, bytes@, lb as int);
                lemma_lex_cmp_zero(el, c);
                if e > lb {
                    lemma_dk_order(offs@, bytes@, e, lb as int);
                    if eq {
                        assert(el == c);
                    } else if lex_cmp(ee, c) == 0 {
                        assert(ee == c);
                        lemma_lex_cmp_antisym(ee, el);
                    }
                }
            }
        }
    }
    (lb, eh)
}

/// The translation of values `[lo, hi)` of the buffer into the codes of `pc`.
pub struct PxTask {
    pub pc: KCol,
    pub d: Ghost<bool>,
    pub offs: &'static [u64],
    pub bytes: &'static [u8],
    pub no: usize,
    pub buf: Arc<Vec<u8>>,
    pub bo: Arc<Vec<usize>>,
    pub nul: Arc<Vec<bool>>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub out: Vec<i64>,
}

/// Every value `j` of `[lo, hi)` has its key at `o[j - lo]`.
pub open spec fn px_out(pc: KCol, d: bool, buf: Seq<u8>, bo: Seq<usize>, nul: Seq<bool>, lo: int, hi: int, o: Seq<i64>) -> bool {
    &&& o.len() == hi - lo
    &&& forall|j: int| lo <= j < hi ==> xrel(pc, XM::K(d), bval(buf, bo, nul, j), #[trigger] o[j - lo])
}

impl WorkerTask for PxTask {
    type Output = Vec<i64>;

    open spec fn pre(&self) -> bool {
        &&& kc_dk(self.pc)
        &&& kc_dict(self.pc)
        &&& self.offs@ == kc_offs(self.pc)
        &&& self.bytes@ == kc_bytes(self.pc)
        &&& self.no == self.offs@.len()
        &&& self.bytes@.len() <= usize::MAX
        &&& buf_wf((*self.buf)@, (*self.bo)@, (*self.nul)@, self.n as int)
        &&& self.lo <= self.hi <= self.n
        &&& self.out@.len() == self.hi - self.lo
    }

    open spec fn post(&self, o: Vec<i64>) -> bool {
        px_out(self.pc, self.d@, (*self.buf)@, (*self.bo)@, (*self.nul)@, self.lo as int, self.hi as int, o@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: Vec<i64>) {
        let PxTask { pc, d, offs, bytes, no, buf, bo, nul, n, lo, hi, out } = self;
        let mut out = out;
        let b: &Vec<u8> = &*buf;
        let f: &Vec<usize> = &*bo;
        let z: &Vec<bool> = &*nul;
        let mut j: usize = lo;
        while j < hi
            invariant
                kc_dk(pc),
                kc_dict(pc),
                offs@ == kc_offs(pc),
                bytes@ == kc_bytes(pc),
                no == offs@.len(),
                bytes@.len() <= usize::MAX,
                buf_wf(b@, f@, z@, n as int),
                lo <= j <= hi,
                hi <= n,
                out@.len() == hi - lo,
                forall|j2: int| lo <= j2 < j ==> xrel(pc, XM::K(d@), bval(b@, f@, z@, j2), #[trigger] out@[j2 - lo]),
            decreases hi - j,
        {
            let ghost o0 = out@;
            if z[j] {
                proof {
                    assert forall|x: i64| kc_range(pc, x) implies
                        (eq_true(#[trigger] crate::agent::joins::typed_key_join::xval(pc, XM::K(d@), x), Val::Null) == (x == -1))
                        && (eq_true(Val::Null, crate::agent::joins::typed_key_join::xval(pc, XM::K(d@), x)) == (x == -1)) by {}
                    assert(bval(b@, f@, z@, j as int) == Val::Null);
                }
                out[j - lo] = -1;
            } else {
                proof { assert(f@[j as int] <= f@[j + 1] <= b@.len()); }
                let (lb, eh) = bfind(offs, bytes, b, f[j], f[j + 1], no);
                proof {
                    assert(kc_offs(pc).len() <= 0xffff_ffff);
                }
                let v: i64 = if eh > lb { lb as i64 } else { -1 };
                proof {
                    lemma_xrel_text(pc, d@, btext(b@, f@, j as int), lb as int, eh as int, v);
                }
                out[j - lo] = v;
            }
            proof {
                assert forall|j2: int| lo <= j2 < j + 1 implies xrel(pc, XM::K(d@), bval(b@, f@, z@, j2), #[trigger] out@[j2 - lo]) by {
                    if j2 < j { assert(out@[j2 - lo] == o0[j2 - lo]); }
                }
            }
            j = j + 1;
        }
        out
    }
}

use crate::agent::joins::typed_key_join::eq_true;

/// The keys of every value of the buffer in the codes of `pc`, on worker tasks over ranges of the values (`None`:
/// a worker failed; the caller translates serially).
pub fn px_codes(pc: KCol, Ghost(d): Ghost<bool>, buf: Vec<u8>, bo: Vec<usize>, nul: Vec<bool>, n: usize, workers: usize,
    dispatch: &mut Dispatch) -> (r: Option<Vec<i64>>)
    requires
        kc_dk(pc),
        kc_dict(pc),
        buf_wf(buf@, bo@, nul@, n as int),
        2 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(o) ==> px_out(pc, d, buf@, bo@, nul@, 0, n as int, o@),
{
    let (offs, bytes) = kc_dict_of(&pc);
    let no = offs.len();
    let _bl = bytes.len();
    let ghost (bg, fg, zg) = (buf@, bo@, nul@);
    let ba = Arc::new(buf);
    let fa = Arc::new(bo);
    let za = Arc::new(nul);
    let s0: usize = n / workers;
    let seg: usize = if s0 < PX_SEG { PX_SEG } else { s0 };
    let mut tasks: Vec<PxTask> = Vec::new();
    let mut lo: usize = 0;
    while lo < n
        invariant
            kc_dk(pc),
            kc_dict(pc),
            offs@ == kc_offs(pc),
            bytes@ == kc_bytes(pc),
            no == offs@.len(),
            bytes@.len() <= usize::MAX,
            (*ba)@ == bg, (*fa)@ == fg, (*za)@ == zg,
            buf_wf(bg, fg, zg, n as int),
            seg >= 1,
            lo <= n,
            forall|t: int| 0 <= t < tasks@.len() ==> {
                &&& (#[trigger] tasks@[t]).pre()
                &&& tasks@[t].pc == pc && tasks@[t].d@ == d
                &&& (*tasks@[t].buf)@ == bg && (*tasks@[t].bo)@ == fg && (*tasks@[t].nul)@ == zg
                &&& tasks@[t].lo == (if t == 0 { 0 } else { tasks@[t - 1].hi as int })
                &&& tasks@[t].hi <= lo
            },
            tasks@.len() == 0 ==> lo == 0,
            tasks@.len() > 0 ==> tasks@[tasks@.len() - 1].hi == lo,
        decreases n - lo,
    {
        let hi: usize = if n - lo < seg { n } else { lo + seg };
        let out: Vec<i64> = vec![0i64; hi - lo];
        let ghost t0 = tasks@;
        let task = PxTask { pc, d: Ghost(d), offs, bytes, no, buf: ba.clone(), bo: fa.clone(), nul: za.clone(), n, lo, hi, out };
        tasks.push(task);
        proof {
            assert forall|t: int| 0 <= t < tasks@.len() implies {
                &&& (#[trigger] tasks@[t]).pre()
                &&& tasks@[t].pc == pc && tasks@[t].d@ == d
                &&& (*tasks@[t].buf)@ == bg && (*tasks@[t].bo)@ == fg && (*tasks@[t].nul)@ == zg
                &&& tasks@[t].lo == (if t == 0 { 0 } else { tasks@[t - 1].hi as int })
                &&& tasks@[t].hi <= hi
            } by {
                if t < t0.len() {
                    assert(tasks@[t] == t0[t]);
                    if t > 0 { assert(tasks@[t - 1] == t0[t - 1]); }
                } else {
                    if t > 0 { assert(tasks@[t - 1] == t0[t - 1]); }
                }
            }
        }
        lo = hi;
    }
    let nt = tasks.len();
    if nt > MAX_WORKERS {
        return None;
    }
    let ghost ts = tasks@;
    let outs: Vec<Vec<i64>> = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut r: Vec<i64> = Vec::with_capacity(n);
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            nt == ts.len(),
            outs@.len() == nt,
            buf_wf(bg, fg, zg, n as int),
            forall|t: int| 0 <= t < nt ==> {
                &&& (#[trigger] ts[t]).pre()
                &&& ts[t].pc == pc && ts[t].d@ == d
                &&& (*ts[t].buf)@ == bg && (*ts[t].bo)@ == fg && (*ts[t].nul)@ == zg
                &&& ts[t].lo == (if t == 0 { 0 } else { ts[t - 1].hi as int })
            },
            forall|t: int| 0 <= t < nt ==> #[trigger] ts[t].post(outs@[t]),
            nt == 0 ==> lo == 0,
            nt > 0 ==> ts[nt - 1].hi == lo,
            lo == n,
            r@.len() == (if q == 0 { 0 } else { ts[q - 1].hi as int }),
            forall|j: int| 0 <= j < r@.len() ==> xrel(pc, XM::K(d), bval(bg, fg, zg, j), #[trigger] r@[j]),
        decreases nt - q,
    {
        let o = &outs[q];
        let ghost tq = ts[q as int];
        proof {
            assert(tq.pre());
            assert(tq.post(outs@[q as int]));
            assert(r@.len() == tq.lo);
        }
        let m = o.len();
        let ghost r0 = r@;
        let mut i: usize = 0;
        while i < m
            invariant
                m == o@.len(),
                o@ == outs@[q as int]@,
                px_out(pc, d, bg, fg, zg, tq.lo as int, tq.hi as int, o@),
                i <= m,
                r@.len() == tq.lo + i,
                r0.len() == tq.lo,
                forall|j: int| 0 <= j < r0.len() ==> #[trigger] r@[j] == r0[j],
                forall|j: int| 0 <= j < r0.len() ==> xrel(pc, XM::K(d), bval(bg, fg, zg, j), #[trigger] r0[j]),
                forall|j: int| tq.lo <= j < r@.len() ==> xrel(pc, XM::K(d), bval(bg, fg, zg, j), #[trigger] r@[j]),
            decreases m - i,
        {
            let ghost j = tq.lo + i;
            proof {
                assert(xrel(pc, XM::K(d), bval(bg, fg, zg, j), o@[j - tq.lo]));
            }
            r.push(o[i]);
            i = i + 1;
        }
        proof {
            assert forall|j: int| 0 <= j < r@.len() implies xrel(pc, XM::K(d), bval(bg, fg, zg, j), #[trigger] r@[j]) by {
                if j < r0.len() { assert(r@[j] == r0[j]); }
            }
            assert(r@.len() == tq.hi);
        }
        q = q + 1;
    }
    proof {
        if nt == 0 { assert(n == 0); }
    }
    Some(r)
}

} // verus!
