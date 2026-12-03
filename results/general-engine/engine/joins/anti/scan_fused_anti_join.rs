//! The anti-join of `anti_join` with the left filter fused into the probe: when every left conjunct compiles into one
//! kernel (`single_table_filter::where_kernel`), worker tasks scan contiguous row ranges of the left table, select the passing
//! rows block by block (`block_selection::select`) and probe them at once against the open-addressing set of the right codes
//! (`open_addressing_code_set`), so the list of passing left rows is never built. The output is the unmatched passing rows in row
//! order (the filter of the selection by "unmatched", `afilt`), which equals the `unmatched_rows::anti_idx` output over
//! that selection; the outcome lemma is `anti_join::lemma_out_ok` over a row-id sequence instead of a tuple list.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::relation::null_row;
use crate::schema::schema_spec;
use crate::exec::ast::*;
use crate::flat_tables::TABLE_COUNT;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use crate::engine_link::bag::flat_by;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::relations::from_block_shape::block_spec;
use crate::agent::joins::left::left_join::{NO_CODE, concat_posmap, lemma_tuple_concat, lemma_null_tuple, lemma_prefix_right, extend_prefix};
use crate::agent::joins::left::index_left_join::{table_posmap, lemma_base_tuple};
use crate::agent::joins::left::dictionary_join_keys::*;
use crate::agent::joins::anti::unmatched_rows::{unm, anti_idx, emit_ids, lcs, lemma_anti_range};
use crate::agent::joins::anti::open_addressing_code_set::{OPart, oset_ok, opart_ok, has_code_o, build_oset, PB};
use crate::agent::joins::left::partitioned_code_set::{hmix_exec};
use crate::agent::joins::anti::anti_join_correctness::*;
use crate::agent::joins::anti::anti_join::{kcols_ok, key_setup, lrow_of, lemma_anti_rows, lemma_pair};
use crate::agent::joins::left::left_side_conditions::*;
use crate::agent::filters::scan_kernels::{Kern, RPlan};
use crate::agent::filters::block_selection::{
    lemma_filter_push, sel_wf, fsel_rows, lemma_fsel_empty, select, lemma_fsel_props, lemma_fsel_split, sel_plan
};
use crate::agent::joins::from_block::lemma_and_le;
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_cbnd};
use crate::agent::support::zeroed_buffers::zv_u32;
use crate::agent::relations::tuple_lists::null_tuple;
use crate::agent::relations::sources::Src;
use crate::agent::filters::single_table_filter::{one_env, trows, where_kernel, lemma_input_ok, FCHUNK};

verus! {

// ------------------------------------------------------------------------------------------- meaning

pub open spec fn um(ks: Seq<PKey>, rc: Seq<u64>, id: u32) -> bool {
    pcode(ks, id) == NO_CODE || forall|j: int| 0 <= j < rc.len() ==> #[trigger] rc[j] != pcode(ks, id)
}

pub open spec fn upass(ks: Seq<PKey>, rc: Seq<u64>) -> spec_fn(u32) -> bool {
    |id: u32| um(ks, rc, id)
}

pub open spec fn afilt(ks: Seq<PKey>, rc: Seq<u64>, s: Seq<u32>) -> Seq<u32> {
    s.filter(upass(ks, rc))
}

pub proof fn lemma_afilt_anti(ks: Seq<PKey>, rc: Seq<u64>, s: Seq<u32>, k: int)
    requires 0 <= k <= s.len(),
    ensures emit_ids(s, anti_idx(lcs(ks, s), rc, 0, k)) == afilt(ks, rc, s.take(k)),
    decreases k,
{
    let lc = lcs(ks, s);
    if k == 0 {
        reveal(Seq::filter);
        assert(s.take(0) =~= Seq::<u32>::empty());
        assert(emit_ids(s, anti_idx(lc, rc, 0, 0)) =~= Seq::<u32>::empty());
    } else {
        lemma_afilt_anti(ks, rc, s, k - 1);
        let a0 = anti_idx(lc, rc, 0, k - 1);
        assert(s.take(k) =~= s.take(k - 1).push(s[k - 1]));
        lemma_filter_push(s.take(k - 1), s[k - 1], upass(ks, rc));
        assert(lc[k - 1] == pcode(ks, s[k - 1]));
        assert(unm(lc, rc, k - 1) == um(ks, rc, s[k - 1]));
        if unm(lc, rc, k - 1) {
            assert(anti_idx(lc, rc, 0, k) == a0 + seq![k - 1]);
            assert(emit_ids(s, a0 + seq![k - 1]) =~= emit_ids(s, a0).push(s[k - 1]));
        } else {
            assert(anti_idx(lc, rc, 0, k) =~= a0 + Seq::<int>::empty());
            assert(a0 + Seq::<int>::empty() =~= a0);
        }
    }
}

// ------------------------------------------------------------------------------------------- the block probe

/// What the fused probe reads: the left filter over `np` rows, the probing keys of those rows, the partitioned set
/// of the build codes `rc`.
pub open spec fn fprobe_ok(kn: Option<Kern>, rp: RPlan, ks: Seq<PKey>, np: int, parts: Seq<OPart>, npart: u64, rc: Seq<u64>) -> bool {
    &&& sel_wf(kn, rp, np as nat)
    &&& pkeys_wf(ks, np)
    &&& np < NULL_ID
    &&& oset_ok(parts, rc, npart)
}

/// The unmatched rows among `sel[0 .. c]` (rows below `np`) written to `buf` from `k0` on (the codes staged in blocks
/// of `PB`, their first slots read together before the lookups).
pub fn probe_sel(ks: &Vec<PKey>, sel: &Vec<u32>, c: usize, parts: &Vec<OPart>, npart: u64, Ghost(rc): Ghost<Seq<u64>>,
    Ghost(np): Ghost<int>, buf: &mut Vec<u32>, k0: usize, sc: &mut Vec<u64>) -> (r: (usize, u64))
    requires
        pkeys_wf(ks@, np),
        np < NULL_ID,
        oset_ok(parts@, rc, npart),
        c <= sel@.len(),
        forall|i: int| 0 <= i < c ==> (#[trigger] sel@[i] as int) < np,
        k0 + c <= old(buf)@.len(),
        old(sc)@.len() == PB,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        final(sc)@.len() == PB,
        k0 <= r.0 <= k0 + c,
        final(buf)@.subrange(0, k0 as int) == old(buf)@.subrange(0, k0 as int),
        final(buf)@.subrange(k0 as int, r.0 as int) == afilt(ks@, rc, sel@.take(c as int)),
    no_unwind
{
    let bl = buf.len();
    let ghost blen = buf@.len();
    let ghost b0 = buf@;
    let ghost s = sel@;
    let mut acc: u64 = 0;
    let mut k: usize = k0;
    let mut i: usize = 0;
    proof {
        reveal(Seq::filter);
        assert(s.take(0) =~= Seq::<u32>::empty());
        assert(buf@.subrange(k0 as int, k0 as int) =~= afilt(ks@, rc, s.take(0)));
    }
    while i < c
        invariant
            pkeys_wf(ks@, np),
            np < NULL_ID,
            oset_ok(parts@, rc, npart),
            c <= s.len(),
            s == sel@,
            forall|x: int| 0 <= x < c ==> (#[trigger] s[x] as int) < np,
            i <= c,
            k0 + c <= blen,
            blen == bl,
            buf@.len() == blen,
            sc@.len() == PB,
            k0 <= k <= k0 + i,
            buf@.subrange(0, k0 as int) == b0.subrange(0, k0 as int),
            buf@.subrange(k0 as int, k as int) == afilt(ks@, rc, s.take(i as int)),
        decreases c - i,
    {
        let bs = i;
        let e = if c - i > PB { i + PB } else { c };
        // the block's codes, then their first slots read together
        let mut t: usize = 0;
        while t < e - bs
            invariant
                pkeys_wf(ks@, np),
                bs <= e <= c,
                e - bs <= PB,
                c <= s.len(),
                s == sel@,
                forall|x: int| 0 <= x < c ==> (#[trigger] s[x] as int) < np,
                sc@.len() == PB,
                t <= e - bs,
                forall|x: int| 0 <= x < t ==> #[trigger] sc@[x] == pcode(ks@, s[bs + x]),
            decreases e - bs - t,
        {
            let id = sel[bs + t];
            let b = pcode_exec(ks, id, Ghost(np));
            put(sc, t, b);
            t = t + 1;
        }
        t = 0;
        while t < e - bs
            invariant
                oset_ok(parts@, rc, npart),
                bs <= e,
                e - bs <= PB,
                sc@.len() == PB,
                t <= e - bs,
            decreases e - bs - t,
        {
            let b = sc[t];
            if b != NO_CODE {
                let h = hmix_exec(b);
                let p = h & npart;
                proof {
                    lemma_and_le(h, npart);
                }
                let ps = &parts[p as usize];
                proof {
                    assert(opart_ok(parts@[p as int], rc, npart, p));
                }
                let j = (h >> 8u64) & (ps.span - 1);
                proof {
                    lemma_and_le(h >> 8u64, (ps.span - 1) as u64);
                }
                acc = acc ^ ps.slots[j as usize];
            }
            t = t + 1;
        }
        while i < e
            invariant
                pkeys_wf(ks@, np),
                np < NULL_ID,
                oset_ok(parts@, rc, npart),
                bs <= i <= e,
                e <= c,
                e - bs <= PB,
                c <= s.len(),
                s == sel@,
                forall|x: int| 0 <= x < c ==> (#[trigger] s[x] as int) < np,
                k0 + c <= blen,
                blen == bl,
                buf@.len() == blen,
                sc@.len() == PB,
                forall|x: int| 0 <= x < e - bs ==> #[trigger] sc@[x] == pcode(ks@, s[bs + x]),
                k0 <= k <= k0 + i,
                buf@.subrange(0, k0 as int) == b0.subrange(0, k0 as int),
                buf@.subrange(k0 as int, k as int) == afilt(ks@, rc, s.take(i as int)),
            decreases e - i,
        {
            let id = sel[i];
            let b = sc[i - bs];
            proof {
                assert(sc@[i - bs] == pcode(ks@, s[bs + (i - bs)]));
            }
            let miss = if b == NO_CODE { true } else { !has_code_o(b, parts, npart, Ghost(rc)) };
            proof {
                if b != NO_CODE && !miss {
                    let j = choose|j: int| 0 <= j < rc.len() && #[trigger] rc[j] == b;
                    assert(!um(ks@, rc, id));
                }
                assert(miss == um(ks@, rc, id));
                assert(s.take(i + 1) =~= s.take(i as int).push(id));
                lemma_filter_push(s.take(i as int), id, upass(ks@, rc));
            }
            if miss {
                let ghost bb = buf@;
                put(buf, k, id);
                proof {
                    assert(buf@.subrange(0, k0 as int) =~= bb.subrange(0, k0 as int));
                    assert(buf@.subrange(k0 as int, k + 1) =~= bb.subrange(k0 as int, k as int).push(id));
                }
                k = k + 1;
            } else {
                proof {
                    assert(afilt(ks@, rc, s.take(i + 1)) == afilt(ks@, rc, s.take(i as int)));
                }
            }
            i = i + 1;
        }
    }
    proof {
        assert(s.take(c as int) == s.take(i as int));
    }
    (k, acc)
}

/// Rows selected per block of a scan task.
pub const SB: usize = 0x800;

/// The unmatched passing rows of `lo .. hi` into `buf` (its first `r.0` slots).
pub fn fused_range(kn: &Option<Kern>, rp: &RPlan, n: usize, ks: &Vec<PKey>, parts: &Vec<OPart>, npart: u64,
    Ghost(rc): Ghost<Seq<u64>>, lo: usize, hi: usize, buf: &mut Vec<u32>, sel: &mut Vec<u32>, sc: &mut Vec<u64>) -> (r: (usize, u64))
    requires
        fprobe_ok(*kn, *rp, ks@, n as int, parts@, npart, rc),
        lo <= hi <= n,
        hi - lo <= old(buf)@.len(),
        old(sel)@.len() == SB,
        old(sc)@.len() == PB,
    ensures
        r.0 <= final(buf)@.len(),
        final(buf)@.subrange(0, r.0 as int) == afilt(ks@, rc, fsel_rows(*kn, lo as int, hi as int)),
    no_unwind
{
    let ghost blen = buf@.len();
    let mut acc: u64 = 0;
    let mut k: usize = 0;
    let mut b: usize = lo;
    proof {
        lemma_fsel_empty(*kn, lo as int);
        reveal(Seq::filter);
        assert(buf@.subrange(0, 0) =~= afilt(ks@, rc, fsel_rows(*kn, lo as int, lo as int)));
    }
    while b < hi
        invariant
            fprobe_ok(*kn, *rp, ks@, n as int, parts@, npart, rc),
            lo <= b <= hi,
            hi <= n,
            hi - lo <= blen,
            buf@.len() == blen,
            sel@.len() == SB,
            sc@.len() == PB,
            k <= b - lo,
            buf@.subrange(0, k as int) == afilt(ks@, rc, fsel_rows(*kn, lo as int, b as int)),
        decreases hi - b,
    {
        let e = if hi - b > SB { b + SB } else { hi };
        let c = select(kn, rp, n, b, e, sel);
        proof {
            lemma_fsel_props(*kn, b as int, e as int);
            let fs = fsel_rows(*kn, b as int, e as int);
            assert(sel@.take(c as int) =~= sel@.subrange(0, c as int));
            assert forall|i: int| 0 <= i < c implies (#[trigger] sel@[i] as int) < n by {
                assert(sel@[i] == sel@.subrange(0, c as int)[i]);
                assert((fs[i] as int) < e);
            }
        }
        let ghost bb = buf@;
        let (k2, a) = probe_sel(ks, sel, c, parts, npart, Ghost(rc), Ghost(n as int), buf, k, sc);
        acc = acc ^ a;
        proof {
            let f0 = fsel_rows(*kn, lo as int, b as int);
            let f1 = fsel_rows(*kn, b as int, e as int);
            lemma_fsel_split(*kn, lo as int, b as int, e as int);
            Seq::filter_distributes_over_add(f0, f1, upass(ks@, rc));
            assert(sel@.take(c as int) == f1);
            assert(buf@.subrange(0, k2 as int) =~= buf@.subrange(0, k as int) + buf@.subrange(k as int, k2 as int));
        }
        k = k2;
        b = e;
    }
    (k, acc)
}

/// One fused task: the unmatched passing rows of `lo .. hi` into its buffer (output `(buf, k)`: the first `k`).
pub struct AFTask {
    pub kn: Arc<Option<Kern>>,
    pub rp: Arc<RPlan>,
    pub n: usize,
    pub ks: Arc<Vec<PKey>>,
    pub parts: Arc<Vec<OPart>>,
    pub npart: u64,
    pub rc: Ghost<Seq<u64>>,
    pub lo: usize,
    pub hi: usize,
    pub buf: Vec<u32>,
    pub sel: Vec<u32>,
    pub sc: Vec<u64>,
}

impl WorkerTask for AFTask {
    type Output = (Vec<u32>, usize, u64);

    open spec fn pre(&self) -> bool {
        &&& fprobe_ok(*self.kn, *self.rp, (*self.ks)@, self.n as int, (*self.parts)@, self.npart, self.rc@)
        &&& self.lo <= self.hi <= self.n
        &&& self.hi - self.lo <= self.buf@.len()
        &&& self.sel@.len() == SB
        &&& self.sc@.len() == PB
    }

    open spec fn post(&self, out: (Vec<u32>, usize, u64)) -> bool {
        &&& out.1 <= out.0@.len()
        &&& out.0@.subrange(0, out.1 as int) == afilt((*self.ks)@, self.rc@, fsel_rows(*self.kn, self.lo as int, self.hi as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<u32>, usize, u64)) {
        let AFTask { kn, rp, n, ks, parts, npart, rc, lo, hi, buf, sel, sc } = self;
        let mut b = buf;
        let mut sl = sel;
        let mut c = sc;
        let (k, acc) = fused_range(&*kn, &*rp, n, &*ks, &*parts, npart, rc, lo, hi, &mut b, &mut sl, &mut c);
        (b, k, acc)
    }
}

/// The unmatched passing rows of the whole left table (`n` rows), in row order, scanned in contiguous ranges on up
/// to `workers` tasks (`None`: a worker failed).
pub fn fused_probe(kn: &Arc<Option<Kern>>, rp: &Arc<RPlan>, n: usize, ks: &Arc<Vec<PKey>>, parts: &Arc<Vec<OPart>>,
    npart: u64, Ghost(rc): Ghost<Seq<u64>>, workers: usize, dispatch: &mut Dispatch) -> (r: Option<Vec<u32>>)
    requires
        fprobe_ok(**kn, **rp, (**ks)@, n as int, (**parts)@, npart, rc),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(v) ==> v@ == afilt((**ks)@, rc, fsel_rows(**kn, 0, n as int)),
{
    let ghost ksv = (**ks)@;
    let knr: &Option<Kern> = &**kn;
    let ghost knv = *knr;
    let mut nt: usize = 1;
    if workers > 1 && n >= 2 * FCHUNK {
        nt = n / FCHUNK;
        if nt > workers {
            nt = workers;
        }
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1;
    }
    let mut tasks: Vec<AFTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            ksv == (**ks)@,
            knv == **kn,
            fprobe_ok(knv, **rp, ksv, n as int, (**parts)@, npart, rc),
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& (*tasks@[q].ks)@ == ksv
                &&& *tasks@[q].kn == knv
                &&& tasks@[q].rc@ == rc
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, n as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, n as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, n as int);
            assert(i * size <= n) by (nonlinear_arith) requires i < nt, size * nt <= n, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= n) by (nonlinear_arith) requires i + 1 < nt, size * nt <= n, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { n } else { lo + size };
        proof {
            assert(lo as int == chunk_lo(i as int, size as int, nt as int, n as int));
            assert(hi as int == chunk_lo(i + 1, size as int, nt as int, n as int));
        }
        let task = AFTask {
            kn: kn.clone(),
            rp: rp.clone(),
            n,
            ks: ks.clone(),
            parts: parts.clone(),
            npart,
            rc: Ghost(rc),
            lo,
            hi,
            buf: zv_u32(hi - lo),
            sel: crate::agent::expressions::block_evaluation::padded(SB, 0u32),
            sc: crate::agent::expressions::block_evaluation::padded(PB, 0u64),
        };
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs: Vec<(Vec<u32>, usize, u64)> = if nt == 1 {
        let mut tk = tasks;
        let t0 = tk.remove(0);
        let o = t0.run();
        let mut v: Vec<(Vec<u32>, usize, u64)> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    let mut total: usize = 0;
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            outs@.len() == nt,
            total <= n,
        decreases nt - q,
    {
        let k = outs[q].1;
        if k > n - total {
            return None;
        }
        total = total + k;
        q = q + 1;
    }
    let mut res: Vec<u32> = Vec::with_capacity(total);
    proof {
        assert(0 * size == 0) by (nonlinear_arith);
        assert(chunk_lo(0, size as int, nt as int, n as int) == 0);
        lemma_fsel_empty(knv, 0);
        reveal(Seq::filter);
        assert(res@ =~= afilt(ksv, rc, fsel_rows(knv, 0, 0)));
    }
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            size * nt <= n,
            outs@.len() == nt,
            ts.len() == nt,
            forall|j: int| 0 <= j < nt ==> {
                &&& (#[trigger] ts[j]).post(outs@[j])
                &&& (*ts[j].ks)@ == ksv
                &&& *ts[j].kn == knv
                &&& ts[j].rc@ == rc
                &&& ts[j].lo == chunk_lo(j, size as int, nt as int, n as int)
                &&& ts[j].hi == chunk_lo(j + 1, size as int, nt as int, n as int)
            },
            0 <= chunk_lo(q as int, size as int, nt as int, n as int) <= n,
            res@ == afilt(ksv, rc, fsel_rows(knv, 0, chunk_lo(q as int, size as int, nt as int, n as int))),
        decreases nt - q,
    {
        let o = &outs[q];
        proof {
            assert(ts[q as int].post(outs@[q as int]));
            lemma_cbnd(q as int, size as int, nt as int, n as int);
            let a = chunk_lo(q as int, size as int, nt as int, n as int);
            let b = chunk_lo(q + 1, size as int, nt as int, n as int);
            lemma_fsel_split(knv, 0, a, b);
            Seq::filter_distributes_over_add(fsel_rows(knv, 0, a), fsel_rows(knv, a, b), upass(ksv, rc));
        }
        extend_prefix(&mut res, &o.0, o.1);
        q = q + 1;
    }
    proof {
        assert(chunk_lo(nt as int, size as int, nt as int, n as int) == n);
    }
    Some(res)
}

// ------------------------------------------------------------------------------------------- the outcome

pub proof fn lemma_out_rows_s<'a>(db: Database, tabs: &Tables, tl: usize, t: usize, lids: Seq<u32>, a: Seq<int>,
    inputs: Seq<Input<'a>>, out: &RowSet)
    requires
        tables_ok(tabs, db),
        tl < TABLE_COUNT,
        t < TABLE_COUNT,
        tabs.rows@[tl as int] < NULL_ID,
        tabs.rows@[t as int] < NULL_ID,
        inputs == seq![Input::<'a>::Base(tl), Input::<'a>::Base(t)],
        forall|i: int| 0 <= i < lids.len() ==> (#[trigger] lids[i] as int) < tabs.rows@[tl as int],
        forall|r: int| 0 <= r < a.len() ==> 0 <= #[trigger] a[r] < lids.len(),
        out.n == a.len(),
        out.ids@.len() == 2,
        out.ids@[0]@ == emit_ids(lids, a),
        out.ids@[1]@ == Seq::new(out.n as nat, |r: int| NULL_ID),
    ensures
        inputs_wf(db, inputs),
        rowset_wf(db, inputs, out),
        src_rows(db, inputs, out) == Seq::new(a.len(), |r: int| trows(db, tl as int, lids)[a[r]] + null_row(table_width(t as int))),
{
    let lin = seq![Input::<'a>::Base(tl)];
    let rin = seq![Input::<'a>::Base(t)];
    let lrows = trows(db, tl as int, lids);
    let wr = table_width(t as int);
    assert(table_ok(tabs, db, tl as int));
    assert(table_ok(tabs, db, t as int));
    assert(inputs =~= lin + rin);
    assert forall|k: int| 0 <= k < inputs.len() implies input_wf(db, #[trigger] &inputs[k]) by {
        if k == 0 { assert(inputs[0] == Input::<'a>::Base(tl)); } else { assert(inputs[1] == Input::<'a>::Base(t)); }
    }
    lemma_null_tuple(db, rin);
    assert(null_tuple(1) =~= seq![NULL_ID]);
    assert(rin[0] == Input::<'a>::Base(t));
    assert(prefix_width(rin, 0) == 0);
    assert(input_width(&rin[0]) == wr);
    assert(prefix_width(rin, 1) == wr);
    let orows = Seq::new(a.len(), |r: int| lrows[a[r]] + null_row(wr));
    assert forall|r: int| 0 <= r < out.n implies tuple_ok(db, inputs, #[trigger] src_tuple(out, r))
        && tuple_row(db, inputs, src_tuple(out, r)) == orows[r] by {
        let i = a[r];
        let id = lids[i];
        let lt = seq![id];
        assert(out.ids@[0]@[r] == id);
        assert(src_tuple(out, r) =~= lt + seq![NULL_ID]);
        assert(lin[0] == Input::<'a>::Base(tl));
        assert(tuple_ok(db, lin, lt)) by {
            assert(lt[0] == id);
            assert(input_len(db, &lin[0]) == tabs.rows@[tl as int]);
        }
        assert(tuple_ok(db, rin, seq![NULL_ID]));
        lemma_tuple_concat(db, lin, rin, lt, seq![NULL_ID]);
        lemma_base_tuple(db, lin, tl, id);
        assert(lrows[i] == db.tables[tl as int][id as int]);
        assert(slot_row(db, &lin[0], id) == db.tables[tl as int][id as int]);
    }
    assert(rowset_wf(db, inputs, out));
    assert(src_rows(db, inputs, out) =~= orows);
}

pub proof fn lemma_rows_anti_s(db: Database, tabs: &Tables, c: Row, onp: Pred, tl: usize, t: usize, ks: Seq<(usize, usize)>,
    lids: Seq<u32>, pks: Seq<PKey>, bks: Seq<BKey>, rcs: Seq<u64>)
    requires
        tables_ok(tabs, db),
        tl < TABLE_COUNT,
        t < TABLE_COUNT,
        tabs.rows@[tl as int] > 0,
        tabs.rows@[t as int] > 0,
        tabs.rows@[tl as int] < NULL_ID,
        forall|i: int| 0 <= i < lids.len() ==> (#[trigger] lids[i] as int) < tabs.rows@[tl as int],
        on_keys_ok(onp, ks, c.len(), c.len() + table_width(tl as int), c.len() + table_width(tl as int) + table_width(t as int)),
        kcols_ok(tabs, tl as int, t as int, c.len() as int, table_width(tl as int) as int, ks, pks, bks),
        pkeys_wf(pks, tabs.rows@[tl as int] as int),
        bkeys_wf(bks, tabs.rows@[t as int] as int),
        keys_agree(pks, bks),
        rcs == Seq::new(tabs.rows@[t as int] as nat, |j: int| bcode(bks, j)),
    ensures ({
        let lrows = trows(db, tl as int, lids);
        let lc = lcs(pks, lids);
        let ha = anti_block(db, c, db.tables[t as int], onp, table_width(t as int));
        &&& lc.len() == lrows.len()
        &&& forall|i: int| 0 <= i < lrows.len() ==> ha(#[trigger] lrows[i])
            == if unm(lc, rcs, i) { seq![lrows[i] + null_row(table_width(t as int))] } else { Seq::<Row>::empty() }
    }),
{
    let lrows = trows(db, tl as int, lids);
    let lc = lcs(pks, lids);
    let rr = db.tables[t as int];
    let wr = table_width(t as int);
    let ha = anti_block(db, c, rr, onp, wr);
    assert(table_ok(tabs, db, tl as int));
    assert(table_ok(tabs, db, t as int));
    assert forall|i: int| 0 <= i < lrows.len() implies ha(#[trigger] lrows[i])
        == if unm(lc, rcs, i) { seq![lrows[i] + null_row(wr)] } else { Seq::<Row>::empty() } by {
        let id = lids[i];
        assert(lrows[i] == lrow_of(db, tl as int, id));
        assert(lc[i] == pcode(pks, id));
        assert forall|j: int| 0 <= j < rr.len() implies
            (#[trigger] eval_pred(db, c + lrows[i] + rr[j], onp) == Ok::<Truth, SqlError>(Truth::True)) == (lc[i] != NO_CODE && rcs[j] == lc[i]) by {
            lemma_pair(db, tabs, c, onp, ks, tl, t, pks, bks, id, j);
        }
        if unm(lc, rcs, i) {
            assert(!exists|j: int| 0 <= j < rr.len() && #[trigger] eval_pred(db, c + lrows[i] + rr[j], onp) == Ok::<Truth, SqlError>(Truth::True));
        } else {
            let j = choose|j: int| 0 <= j < rcs.len() && #[trigger] rcs[j] == lc[i];
            assert(eval_pred(db, c + lrows[i] + rr[j], onp) == Ok::<Truth, SqlError>(Truth::True));
        }
    }
}

pub proof fn lemma_out_ok_s<'a>(db: Database, tabs: &Tables, c: Row, pv: Pred, onp: Pred, tl: usize, t: usize, ks: Seq<(usize, usize)>,
    cv: Seq<Pred>, lids: Seq<u32>, pks: Seq<PKey>, bks: Seq<BKey>, rcs: Seq<u64>, inputs: Seq<Input<'a>>, out: &RowSet)
    requires
        tables_ok(tabs, db),
        tl < TABLE_COUNT,
        t < TABLE_COUNT,
        tabs.rows@[tl as int] > 0,
        tabs.rows@[t as int] > 0,
        tabs.rows@[tl as int] < NULL_ID,
        tabs.rows@[t as int] < NULL_ID,
        inputs == seq![Input::<'a>::Base(tl), Input::<'a>::Base(t)],
        forall|i: int| 0 <= i < lids.len() ==> (#[trigger] lids[i] as int) < tabs.rows@[tl as int],
        on_keys_ok(onp, ks, c.len(), c.len() + table_width(tl as int), c.len() + table_width(tl as int) + table_width(t as int)),
        kcols_ok(tabs, tl as int, t as int, c.len() as int, table_width(tl as int) as int, ks, pks, bks),
        pkeys_wf(pks, tabs.rows@[tl as int] as int),
        bkeys_wf(bks, tabs.rows@[t as int] as int),
        keys_agree(pks, bks),
        rcs == Seq::new(tabs.rows@[t as int] as nat, |j: int| bcode(bks, j)),
        where_ok(and_conjs(pv), cv, c.len() + table_width(tl as int), ks),
        bag_ok(db, c, qleft(cv, tl as nat), trows(db, tl as int, lids)),
        out.n == anti_idx(lcs(pks, lids), rcs, 0, lids.len() as int).len(),
        out.ids@.len() == 2,
        out.ids@[0]@ == emit_ids(lids, anti_idx(lcs(pks, lids), rcs, 0, lids.len() as int)),
        out.ids@[1]@ == Seq::new(out.n as nat, |r: int| NULL_ID),
    ensures
        inputs_wf(db, inputs),
        rowset_wf(db, inputs, out),
        bag_ok(db, c, Query::Filter { pred: pv, input: Box::new(Query::LeftJoin { left: Box::new(Query::Table(tl as nat)),
            right: Box::new(Query::Table(t as nat)), on: onp }) }, src_rows(db, inputs, out)),
{
    let lc = lcs(pks, lids);
    let nl = lids.len() as int;
    let a = anti_idx(lc, rcs, 0, nl);
    let lrows = trows(db, tl as int, lids);
    let rr = db.tables[t as int];
    let wr = table_width(t as int);
    let ha = anti_block(db, c, rr, onp, wr);
    lemma_anti_range(lc, rcs, 0, nl);
    lemma_out_rows_s(db, tabs, tl, t, lids, a, inputs, out);
    lemma_rows_anti_s(db, tabs, c, onp, tl, t, ks, lids, pks, bks, rcs);
    lemma_anti_rows(lrows, ha, lc, rcs, wr, nl);
    assert(lrows.take(nl) =~= lrows);
    assert(table_ok(tabs, db, tl as int));
    assert(table_ok(tabs, db, t as int));
    assert forall|i: int, j: int| 0 <= i < db.tables[tl as int].len() && 0 <= j < rr.len() implies
        #[trigger] eval_pred(db, c + db.tables[tl as int][i] + rr[j], onp) is Ok by {
        lemma_pair(db, tabs, c, onp, ks, tl, t, pks, bks, i as u32, j);
        assert(lrow_of(db, tl as int, i as u32) == db.tables[tl as int][i]);
    }
    lemma_anti_link(db, c, pv, tl as nat, t as nat, onp, cv, ks, lrows, src_rows(db, inputs, out));
}

// ------------------------------------------------------------------------------------------- the statement

/// The anti-join with the left conjuncts `cl` fused into the probe (see the module header; `None`: a left conjunct
/// without a kernel, a check failed or a worker failed: the caller evaluates the left block itself).
#[verifier::spinoff_prover]
pub fn anti_fused<'a>(cl: &Vec<&'a EPred>, tl: usize, t: usize, wl: usize, wr: usize, ks: &Vec<(usize, usize)>,
    ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(pv): Ghost<Pred>, Ghost(onp): Ghost<Pred>) -> (r: Option<Src<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        tl < TABLE_COUNT,
        t < TABLE_COUNT,
        tabs.rows@[tl as int] > 0,
        tabs.rows@[t as int] > 0,
        tabs.rows@[tl as int] < NULL_ID,
        tabs.rows@[t as int] < NULL_ID,
        tabs.rows@[t as int] <= (usize::MAX - 1) / 2,
        wl == table_width(tl as int),
        wr == table_width(t as int),
        ctx@.len() + wl + wr <= usize::MAX,
        block_spec(qleft(conj_views(cl@), tl as nat), Query::Table(tl as nat), conj_views(cl@)),
        on_keys_ok(onp, ks@, ctx@.len() as nat, (ctx@.len() + wl) as nat, (ctx@.len() + wl + wr) as nat),
        where_ok(and_conjs(pv), conj_views(cl@), (ctx@.len() + wl) as nat, ks@),
    ensures
        r matches Some(s) ==> {
            &&& inputs_wf(db, s.inputs@)
            &&& posmap_ok(s.posmap@, s.inputs@)
            &&& rowset_wf(db, s.inputs@, &s.rs)
            &&& bag_ok(db, svals_view(ctx@), Query::Filter { pred: pv, input: Box::new(Query::LeftJoin {
                    left: Box::new(Query::Table(tl as nat)), right: Box::new(Query::Table(t as nat)), on: onp }) },
                    src_rows(db, s.inputs@, &s.rs))
            &&& s.posmap@.len() == table_width(tl as int) + table_width(t as int)
        },
{
    let n0 = tabs.rows[tl];
    let nr = tabs.rows[t];
    let ghost c = svals_view(ctx@);
    let ghost cv = conj_views(cl@);
    let ghost ql = qleft(cv, tl as nat);
    let mut linputs: Vec<Input<'a>> = Vec::new();
    linputs.push(Input::Base(tl));
    proof {
        assert(c.len() == ctx@.len());
        assert(table_ok(tabs, db, tl as int));
        assert(table_ok(tabs, db, t as int));
        assert(inputs_wf(db, linputs@)) by {
            assert forall|k: int| 0 <= k < linputs@.len() implies input_wf(db, #[trigger] &linputs@[k]) by {
                assert(k == 0);
            }
        }
    }
    let lpm = crate::agent::relations::from_block_shape::make_posmap(&linputs, tabs, Ghost(db));
    let kn = {
        let env = Env { ctx, tabs, inputs: &linputs, posmap: &lpm };
        proof {
            assert(one_env(db, &env, tl));
        }
        let cls = crate::agent::planning::conjunct_totality::env_classes(&env, Ghost(db))?;
        let subs = crate::agent::planning::subquery_conjunct_plans::plain_subs(&env, cl, Ghost(db));
        if !crate::agent::planning::conjunct_totality::check_total(&env, cl, &subs, &cls, Ghost(db)) {
            return None;
        }
        let kn = where_kernel(&env, cl, n0, Ghost(db), Ghost(tl))?;
        proof {
            lemma_input_ok(db, &env, tl, ql, cv, kn);
        }
        kn
    };
    let ghost lids = fsel_rows(kn, 0, n0 as int);
    proof {
        assert(bag_ok(db, c, ql, trows(db, tl as int, lids)));
        lemma_fsel_props(kn, 0, n0 as int);
    }
    let (pk, bk) = key_setup(tabs, tl, t, ctx.len(), wl, wr, ks, workers, dispatch, Ghost(db))?;
    let rp = sel_plan(&kn, Ghost(n0 as nat));
    let ghost pks = pk@;
    let ghost bks = bk@;
    let ghost rcs = Seq::new(nr as nat, |j: int| bcode(bks, j));
    let ba = Arc::new(bk);
    let (parts, npart) = build_oset(&ba, nr, Ghost(pks), Ghost(n0 as int), workers, dispatch)?;
    let ka = Arc::new(pk);
    let pa = Arc::new(parts);
    let kna = Arc::new(kn);
    let rpa = Arc::new(rp);
    let out0 = fused_probe(&kna, &rpa, n0, &ka, &pa, npart, Ghost(rcs), workers, dispatch)?;
    let m = out0.len();
    let out1: Vec<u32> = vec![NULL_ID; m];
    proof {
        assert(out1@ =~= Seq::new(m as nat, |r: int| NULL_ID));
        lemma_afilt_anti(pks, rcs, lids, lids.len() as int);
        assert(lids.take(lids.len() as int) =~= lids);
    }
    let mut ids: Vec<Vec<u32>> = Vec::new();
    ids.push(out0);
    ids.push(out1);
    let out = RowSet { n: m, ids };
    let rpm = table_posmap(t, wr, Ghost(db));
    let ghost lin = linputs@;
    let ghost rin = seq![Input::<'a>::Base(t)];
    proof {
        assert(lin =~= seq![Input::<'a>::Base(tl)]);
    }
    let pm = concat_posmap(&lpm, &rpm, 1, Ghost(lin), Ghost(rin));
    let mut inputs = linputs;
    inputs.push(Input::Base(t));
    proof {
        assert(inputs@ =~= lin + rin);
        assert(inputs@ =~= seq![Input::<'a>::Base(tl), Input::<'a>::Base(t)]);
        lemma_out_ok_s(db, tabs, c, pv, onp, tl, t, ks@, cv, lids, pks, bks, rcs, inputs@, &out);
        lemma_prefix_right(lin, rin, 1);
        assert(lin[0] == Input::<'a>::Base(tl));
        assert(rin[0] == Input::<'a>::Base(t));
        assert(prefix_width(lin, 0) == 0);
        assert(prefix_width(rin, 0) == 0);
        assert(input_width(&lin[0]) == table_width(tl as int));
        assert(input_width(&rin[0]) == table_width(t as int));
        assert(prefix_width(lin, 1) == table_width(tl as int));
        assert(prefix_width(rin, 1) == table_width(t as int));
    }
    Some(Src { inputs, posmap: pm, rs: out })
}

} // verus!
