//! Key integer ranges of the fused scan's GROUP BY keys over one base table (`fused_scan_aggregation`), for the dense group
//! space: a dictionary key ranges over its codes, a CASE key over its branches, a key column with a key index over
//! the index's values; a value key over a stored column (numbers, dates, the years of dates) takes the smallest and
//! largest value of the column, from an even sample of its rows (`exact == false`) or from every row (a parallel
//! pass, `exact`). The ranges only size the group space: a selected row whose key integer falls outside them makes
//! the scan fail (the plan's digits are checked per row), and the caller then retries with exact ranges.
use vstd::prelude::*;
use crate::exec::ast::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::compiled_expressions::{nx_clone, nx_spec, NExpr, year_nu};
use crate::agent::aggregation::dense::computed_key_group_by::kf_dec;
use crate::agent::expressions::compiled_expressions::year_of;
use std::sync::Arc;
use crate::agent::expressions::key_expressions::{KFn, kf_int, kf_wf, TAB_MAX};
use crate::agent::storage_access::typed_column_reads::{NCol, ncol_len, ncol_copy};

verus! {

/// Rows read by a sampled range.
pub const KSAMPLE: usize = 0x4000;
/// Smallest number of rows per task of an exact range.
pub const KCHUNK: usize = 0x10_0000;

fn rcol_len(c: &NCol) -> (r: usize)
    ensures r == ncol_len(*c),
{
    match c {
        NCol::I32(v) => v.len(),
        NCol::I64(v) => v.len(),
        NCol::N(v) => v.len(),
    }
}

/// The smallest and largest value of rows `lo .. hi` of a column.
fn range_rows(c: &NCol, lo: usize, hi: usize) -> (r: (i128, i128))
    requires lo < hi <= ncol_len(*c),
    no_unwind
{
    let mut mn: i128 = i128::MAX;
    let mut mx: i128 = i128::MIN;
    match c {
        NCol::I32(v) => {
            let mut a: i32 = i32::MAX;
            let mut b: i32 = i32::MIN;
            let mut i: usize = lo;
            while i < hi
                invariant hi <= v@.len(), lo <= i <= hi,
                decreases hi - i,
            {
                let x = v[i];
                a = if x < a { x } else { a };
                b = if x > b { x } else { b };
                i = i + 1;
            }
            mn = a as i128;
            mx = b as i128;
        },
        NCol::I64(v) => {
            let mut a: i64 = i64::MAX;
            let mut b: i64 = i64::MIN;
            let mut i: usize = lo;
            while i < hi
                invariant hi <= v@.len(), lo <= i <= hi,
                decreases hi - i,
            {
                let x = v[i];
                a = if x < a { x } else { a };
                b = if x > b { x } else { b };
                i = i + 1;
            }
            mn = a as i128;
            mx = b as i128;
        },
        NCol::N(v) => {
            let mut i: usize = lo;
            while i < hi
                invariant hi <= v@.len(), lo <= i <= hi,
                decreases hi - i,
            {
                let x = v[i];
                mn = if x < mn { x } else { mn };
                mx = if x > mx { x } else { mx };
                i = i + 1;
            }
        },
    }
    (mn, mx)
}

/// The smallest and largest value of an even sample of a column's rows (the first and the last row included).
fn range_sampled(c: &NCol, len: usize) -> (r: (i128, i128))
    requires len >= 1, len == ncol_len(*c),
{
    let s = if len < KSAMPLE { len } else { KSAMPLE };
    let mut mn: i128 = i128::MAX;
    let mut mx: i128 = i128::MIN;
    let mut q: usize = 0;
    while q <= s
        invariant 1 <= s <= KSAMPLE, len >= 1, len == ncol_len(*c),
        decreases s + 1 - q,
    {
        // row q * (len - 1) / s (q = s: the last row)
        proof {
            assert((q as u128) * ((len - 1) as u128) <= (KSAMPLE as u128) * 0xffff_ffff_ffff_ffffu128) by (nonlinear_arith)
                requires q <= KSAMPLE, (len - 1) as u128 <= 0xffff_ffff_ffff_ffffu128;
        }
        let i: usize = ((q as u128) * ((len - 1) as u128) / (s as u128)) as usize;
        if i < len {
            let (a, b) = range_rows(c, i, i + 1);
            mn = if a < mn { a } else { mn };
            mx = if b > mx { b } else { mx };
        }
        q = q + 1;
    }
    (mn, mx)
}

fn rcol_at(c: &NCol, i: usize) -> (r: Option<i128>) {
    match c {
        NCol::I32(v) => if i < v.len() { Some(v[i] as i128) } else { None },
        NCol::I64(v) => if i < v.len() { Some(v[i] as i128) } else { None },
        NCol::N(v) => if i < v.len() { Some(v[i]) } else { None },
    }
}

/// `b` decodes every key integer it computes as `a` does on the same tuple.
pub open spec fn key_refines(a: KFn, b: KFn) -> bool {
    forall|tup: Seq<u32>| #[trigger] kf_int(b, tup) is Some ==> kf_int(a, tup) is Some
        && kf_dec(b, kf_int(b, tup)->Some_0) == kf_dec(a, kf_int(a, tup)->Some_0)
}

/// A value key over a stored column with few distinct values in a wide range, as codes of the values of an even
/// sample of the column (`None`: a narrow range, or many values).
fn tab_key(kf: &KFn, c: &NCol, len: usize) -> (r: Option<(KFn, usize)>)
    requires kf_wf(*kf), kf is Num, len >= 1, len == ncol_len(*c),
    ensures r matches Some((k2, nv)) ==> kf_wf(k2) && key_refines(*kf, k2) && 1 <= nv <= TAB_MAX
        && k2 is Tab && (k2->Tab_vals)@.len() == nv,
{
    let (mn, mx) = range_sampled(c, len);
    if mn > mx || mn < -0x1_0000_0000_0000_0000i128 || mx > 0x1_0000_0000_0000_0000i128 {
        return None;
    }
    let range = mx - mn + 1;
    if range <= 64 || range > TAB_MAX as i128 {
        return None;
    }
    let rl = range as usize;
    let mut tab: Vec<u32> = Vec::with_capacity(rl);
    let mut z: usize = 0;
    while z < rl
        invariant z <= rl, tab@.len() == z, forall|o: int| 0 <= o < z ==> #[trigger] tab@[o] == u32::MAX,
        decreases rl - z,
    {
        tab.push(u32::MAX);
        z = z + 1;
    }
    let mut vals: Vec<i128> = Vec::new();
    let s = if len < KSAMPLE { len } else { KSAMPLE };
    let mut q: usize = 0;
    while q <= s
        invariant
            1 <= s <= KSAMPLE,
            len >= 1,
            len == ncol_len(*c),
            mn <= mx <= 0x1_0000_0000_0000_0000i128,
            range == mx - mn + 1,
            rl as int == range as int,
            rl <= TAB_MAX,
            tab@.len() == rl,
            vals@.len() <= q,
            vals@.len() <= KSAMPLE + 1,
            -0x1_0000_0000_0000_0000i128 <= mn <= 0x1_0000_0000_0000_0000i128,
            forall|o: int| 0 <= o < rl && (tab@[o] as int) < vals@.len() ==> #[trigger] vals@[tab@[o] as int] as int == mn + o,
            forall|o: int| 0 <= o < rl ==> #[trigger] tab@[o] == u32::MAX || (tab@[o] as int) < vals@.len(),
        decreases s + 1 - q,
    {
        proof {
            assert((q as u128) * ((len - 1) as u128) <= (KSAMPLE as u128) * 0xffff_ffff_ffff_ffffu128) by (nonlinear_arith)
                requires q <= KSAMPLE, (len - 1) as u128 <= 0xffff_ffff_ffff_ffffu128;
        }
        let i: usize = ((q as u128) * ((len - 1) as u128) / (s as u128)) as usize;
        match rcol_at(c, i) {
            Some(v) => {
                if v >= mn && v <= mx && v - mn < range {
                    let o = (v - mn) as usize;
                    if tab[o] == u32::MAX {
                        let code = vals.len();
                        let ghost t0 = tab@;
                        let ghost v0 = vals@;
                        tab[o] = code as u32;
                        vals.push(v);
                        proof {
                            assert forall|o2: int| 0 <= o2 < rl && (tab@[o2] as int) < vals@.len() implies
                                #[trigger] vals@[tab@[o2] as int] as int == mn + o2 by {
                                if o2 != o as int {
                                    assert(tab@[o2] == t0[o2]);
                                    if t0[o2] != u32::MAX {
                                        assert((t0[o2] as int) < v0.len());
                                        assert(vals@[t0[o2] as int] == v0[t0[o2] as int]);
                                    }
                                }
                            }
                            assert forall|o2: int| 0 <= o2 < rl implies #[trigger] tab@[o2] == u32::MAX || (tab@[o2] as int) < vals@.len() by {
                                if o2 != o as int { assert(tab@[o2] == t0[o2]); }
                            }
                        }
                    }
                }
            },
            None => {},
        }
        q = q + 1;
    }
    let nv = vals.len();
    if nv == 0 || nv * 4 > rl {
        return None;
    }
    match kf {
        KFn::Num { ne, ty } => {
            let ne2 = nx_clone(ne);
            let k2 = KFn::Tab { ne: ne2, ty: *ty, lo: mn, tab: Arc::new(tab), vals: Arc::new(vals) };
            proof {
                assert forall|tup: Seq<u32>| #[trigger] kf_int(k2, tup) is Some implies kf_int(*kf, tup) is Some
                    && kf_dec(k2, kf_int(k2, tup)->Some_0) == kf_dec(*kf, kf_int(*kf, tup)->Some_0) by {
                    let v = nx_spec(*ne, tup)->Some_0;
                    let o = v - mn;
                    assert((tab@[o] as int) < vals@.len());
                    assert(vals@[tab@[o] as int] as int == mn + o);
                }
                assert(kf_wf(k2));
            }
            Some((k2, nv))
        },
        _ => None,
    }
}

/// One task of an exact range: rows `lo .. hi`.
pub struct MTask {
    pub col: NCol,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for MTask {
    type Output = (i128, i128);

    open spec fn pre(&self) -> bool {
        self.lo < self.hi <= ncol_len(self.col)
    }

    open spec fn post(&self, out: (i128, i128)) -> bool {
        true
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (i128, i128)) {
        range_rows(&self.col, self.lo, self.hi)
    }
}

/// The smallest and largest value of every row of a column (worker tasks over row ranges).
fn range_exact(c: &NCol, len: usize, workers: usize, dispatch: &mut Dispatch) -> (r: Option<(i128, i128)>)
    requires len >= 1, len == ncol_len(*c), 1 <= workers <= MAX_WORKERS,
{
    let mut nt = len / KCHUNK;
    if nt > workers {
        nt = workers;
    }
    if nt <= 1 {
        return Some(range_rows(c, 0, len));
    }
    let size = len / nt;
    if size == 0 {
        return Some(range_rows(c, 0, len));
    }
    proof {
        assert(size * nt <= len) by (nonlinear_arith) requires size == len / nt, nt >= 1;
    }
    let mut tasks: Vec<MTask> = Vec::with_capacity(nt);
    let mut q: usize = 0;
    while q < nt
        invariant
            2 <= nt <= MAX_WORKERS,
            size >= 1,
            size * nt <= len,
            len == ncol_len(*c),
            q <= nt,
            tasks@.len() == q,
            forall|t: int| 0 <= t < q ==> (#[trigger] tasks@[t]).pre(),
        decreases nt - q,
    {
        proof {
            assert(q * size + size <= len) by (nonlinear_arith) requires q < nt, size * nt <= len, size >= 0, q >= 0;
        }
        let lo = q * size;
        let hi = if q + 1 == nt { len } else { lo + size };
        let col = match c {
            NCol::I32(v) => NCol::I32(*v),
            NCol::I64(v) => NCol::I64(*v),
            NCol::N(v) => NCol::N(*v),
        };
        tasks.push(MTask { col, lo, hi });
        q = q + 1;
    }
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut mn: i128 = i128::MAX;
    let mut mx: i128 = i128::MIN;
    let mut t: usize = 0;
    while t < outs.len()
        decreases outs.len() - t,
    {
        let (a, b) = outs[t];
        mn = if a < mn { a } else { mn };
        mx = if b > mx { b } else { mx };
        t = t + 1;
    }
    Some((mn, mx))
}

/// The range of a stored column: sampled or exact.
fn col_range(c: &NCol, exact: bool, workers: usize, dispatch: &mut Dispatch) -> (r: Option<(i128, i128)>)
    requires 1 <= workers <= MAX_WORKERS,
{
    let len = rcol_len(c);
    if len == 0 {
        return None;
    }
    let (a, b) = if exact { range_exact(c, len, workers, dispatch)? } else { range_sampled(c, len) };
    if a > b {
        return None;
    }
    Some((a, b))
}

/// The key integer ranges of the keys (`None`: a key without a known range), with value keys of few sampled values
/// over a wide range as table codes (`Tab`); `.3`: some range was sampled.
pub fn key_bounds<'a, 'b>(env: &Env<'a, 'b>, t: usize, keys: &Vec<EExpr>, kfs: Vec<KFn>, exact: bool, workers: usize,
    dispatch: &mut Dispatch) -> (r: Option<(Vec<KFn>, Vec<i128>, Vec<i128>, bool)>)
    requires 1 <= workers <= MAX_WORKERS, forall|i: int| 0 <= i < kfs@.len() ==> kf_wf(#[trigger] kfs@[i]),
    ensures r matches Some((k2, mn, mx, s)) ==> mn@.len() == kfs@.len() && mx@.len() == kfs@.len() && k2@.len() == kfs@.len()
        && forall|i: int| 0 <= i < kfs@.len() ==> kf_wf(#[trigger] k2@[i]) && key_refines(kfs@[i], k2@[i]),
{
    let nk = kfs.len();
    if keys.len() != nk {
        return None;
    }
    let nctx = env.ctx.len();
    let mut sampled = false;
    let mut mn: Vec<i128> = Vec::with_capacity(nk);
    let mut mx: Vec<i128> = Vec::with_capacity(nk);
    let mut k2: Vec<KFn> = Vec::with_capacity(nk);
    let mut i: usize = 0;
    while i < nk
        invariant
            nk == kfs@.len(),
            nk == keys@.len(),
            1 <= workers <= MAX_WORKERS,
            i <= nk,
            mn@.len() == i,
            mx@.len() == i,
            k2@.len() == i,
            forall|q: int| 0 <= q < nk ==> kf_wf(#[trigger] kfs@[q]),
            forall|q: int| 0 <= q < i ==> kf_wf(#[trigger] k2@[q]) && key_refines(kfs@[q], k2@[q]),
        decreases nk - i,
    {
        let mut repl: Option<KFn> = None;
        let (a, b): (i128, i128) = match &kfs[i] {
            KFn::Dict { k, codes, len, offs, bytes } => {
                let no = offs.len();
                if no < 2 {
                    return None;
                }
                (0, (no - 2) as i128)
            },
            KFn::Dk { k, codes, len, offs, bytes } => {
                // every code of a sorted dictionary, the entry count (NULL) included
                let no = offs.len();
                if no < 1 {
                    return None;
                }
                (0, (no - 1) as i128)
            },
            KFn::Case { cs, n, tag, sp, vals } => {
                if *n == 0 {
                    return None;
                }
                (0, (*n - 1) as i128)
            },
            KFn::Num { ne, ty } => {
                // a key column with a key index: the index's values
                let mut ixr: Option<(i128, i128)> = None;
                match &keys[i] {
                    EExpr::Col(pos) => {
                        if *pos >= nctx && *pos - nctx < env.posmap.len() && t < env.tabs.ix.len() {
                            let col = env.posmap[*pos - nctx].1;
                            if col < env.tabs.ix[t].len() {
                                match &env.tabs.ix[t][col] {
                                    Some(ix) => {
                                        if ix.ns >= 2 {
                                            ixr = Some((ix.lo as i128, ix.lo as i128 + (ix.ns - 2) as i128));
                                        }
                                    },
                                    None => {},
                                }
                            }
                        }
                    },
                    _ => {},
                }
                match ixr {
                    Some(r) => r,
                    None => match ne {
                        NExpr::Col { k, col, len } => {
                            if !exact {
                                sampled = true;
                            }
                            let rc = ncol_copy(col);
                            let tk = if exact || rcol_len(&rc) == 0 { None } else { tab_key(&kfs[i], &rc, rcol_len(&rc)) };
                            match tk {
                                Some((kt, nv)) => {
                                    repl = Some(kt);
                                    (0, (nv - 1) as i128)
                                },
                                None => col_range(&rc, exact, workers, dispatch)?,
                            }
                        },
                        _ => { return None; },
                    },
                }
            },
            KFn::Date { k, col, len } => {
                if !exact {
                    sampled = true;
                }
                col_range(&NCol::I32(*col), exact, workers, dispatch)?
            },
            KFn::Year { k, col, len } => {
                if !exact {
                    sampled = true;
                }
                let (d0, d1) = col_range(&NCol::I32(*col), exact, workers, dispatch)?;
                // the years of the days of the range in a table (other days are computed)
                if -0x4000_0000 <= d0 && d0 <= d1 && d1 <= 0x4000_0000 && d1 - d0 < TAB_MAX as i128 {
                    let dlo = d0 as i32;
                    let tl = (d1 - d0 + 1) as usize;
                    let mut tab: Vec<i32> = Vec::with_capacity(tl);
                    let mut o: usize = 0;
                    let mut fits = true;
                    while o < tl
                        invariant
                            tl <= TAB_MAX,
                            -0x4000_0000 <= dlo <= 0x4000_0000,
                            o <= tl,
                            tab@.len() == o,
                            forall|o2: int| 0 <= o2 < o ==> #[trigger] tab@[o2] as int == year_of(dlo + o2),
                        decreases tl - o,
                    {
                        let dd: i32 = (dlo as i64 + o as i64) as i32;
                        let y = year_nu(dd);
                        if y < -0x8000_0000i128 || y > 0x7fff_ffffi128 {
                            fits = false;
                            break;
                        }
                        proof {
                            assert(dd as int == dlo + o);
                        }
                        tab.push(y as i32);
                        o = o + 1;
                    }
                    if fits && o == tl {
                        repl = Some(KFn::YearT { k: *k, col: *col, len: *len, dlo, tab: Arc::new(tab) });
                    }
                }
                (year_nu(d0 as i32), year_nu(d1 as i32))
            },
            _ => { return None; },
        };
        mn.push(a);
        mx.push(b);
        let kq = match repl {
            Some(kt) => kt,
            None => crate::agent::aggregation::dense::computed_key_group_by::kf_clone(&kfs[i]),
        };
        proof {
            assert(key_refines(kfs@[i as int], kq)) by {
                if kq == kfs@[i as int] {
                    assert forall|tup: Seq<u32>| #[trigger] kf_int(kq, tup) is Some implies kf_int(kfs@[i as int], tup) is Some
                        && kf_dec(kq, kf_int(kq, tup)->Some_0) == kf_dec(kfs@[i as int], kf_int(kfs@[i as int], tup)->Some_0) by {}
                }
            }
        }
        k2.push(kq);
        i = i + 1;
    }
    Some((k2, mn, mx, sampled))
}

} // verus!
