//! The rows that the part pass missed (their brand or type was not in the sampled dictionaries), classified again
//! with the completed dictionaries: one `ClassifyTask` per part task's list of missed rows, each with regions of its
//! own (`classify_par`). Every missed row then has its values in the dictionaries and, when it qualifies, its entry in
//! some region (`misses_cov`).
//!
//! Before that, the dictionaries are completed in parallel (`complete_misses`): each part task has filed its
//! missed rows under `nq` buckets by the hash of the value the dictionary lacks (`split_row`), and a `DedupTask` per
//! bucket and column collects that bucket's values that the sampled dictionary lacks in a dictionary of its own,
//! with their flags. The completed dictionary is the sampled one followed by these segments (`common::multi_dict`):
//! the calling thread only links them, and concatenates the flags.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask};
use crate::agent::sem_row::*;
use crate::agent::model::*;
use crate::agent::cols::*;
use crate::agent::parts::*;
use crate::agent::dicts::{copy_u32, dict_id, prefix_of, extend_brand_flags, extend_type_flags};
use crate::agent::common::multi_dict::*;
use crate::spec::value::*;
use crate::agent::sem_sub::like_res;
use crate::agent::common::text_dict::*;
use crate::gendb_entry::parallel::MAX_WORKERS;
use crate::agent::common::key_index::*;

verus! {

/// The first `n` rows of `rows`: their values are in the dictionaries, and a qualifying row has its entry in `reg`.
pub open spec fn rows_done(rows: Seq<u32>, reg: Regions, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, plan: Plan,
    sv: StoresView, ps: Seq<Literal>, n: int) -> bool {
    forall|i: int| 0 <= i < n ==> ({
        let a = #[trigger] rows[i] as int;
        &&& !missed(kb, kt, sv, ps, a)
        &&& part_ok(sv, ps, a) ==> row_held(reg, kb, kt, szl, plan, sv, a)
    })
}

/// Row `a`'s values are in the dictionaries, and if it qualifies, some region of `ex` holds its entry.
pub open spec fn misses_cov(ex: Seq<Regions>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, plan: Plan, sv: StoresView,
    ps: Seq<Literal>, a: int) -> bool {
    &&& !missed(kb, kt, sv, ps, a)
    &&& part_ok(sv, ps, a) ==> exists|w: int| 0 <= w < ex.len() && row_held(#[trigger] ex[w], kb, kt, szl, plan, sv, a)
}

/// Classifies a list of part rows with the dictionaries of `ctx`.
pub struct ClassifyTask {
    pub ctx: Arc<PartCtx>,
    pub rows: Vec<u32>,
}

impl WorkerTask for ClassifyTask {
    type Output = Option<Regions>;

    open spec fn pre(&self) -> bool {
        &&& ctx_ok(*self.ctx)
        &&& forall|i: int| 0 <= i < self.rows@.len() ==> (#[trigger] self.rows@[i]) < self.ctx.c.np
    }

    open spec fn post(&self, out: Option<Regions>) -> bool {
        let t = *self.ctx;
        out matches Some(reg) ==> entries_valid(reg, 0, t.c.np as int, t.bdict.keys(), t.tdict.keys(), t.szl@, t.plan, t.sv@, t.ps@)
            && rows_done(self.rows@, reg, t.bdict.keys(), t.tdict.keys(), t.szl@, t.plan, t.sv@, t.ps@, self.rows@.len() as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.rows.len() as u64)
    }

    fn run(self) -> (out: Option<Regions>) {
        let ClassifyTask { ctx, rows } = self;
        let t: &PartCtx = &*ctx;
        let ghost (sv, ps) = (t.sv@, t.ps@);
        let ghost (kb, kt, szl, plan) = (t.bdict.keys(), t.tdict.keys(), t.szl@, t.plan);
        let np = t.c.np;
        let mut reg = new_regions(t.plan.count);
        proof {
            lemma_regions_empty(reg, 0, kb, kt, szl, plan, sv, ps);
            lemma_valid_widen(reg, 0, 0, np as int, kb, kt, szl, plan, sv, ps);
        }
        let m = rows.len();
        let mut i: usize = 0;
        while i < m
            invariant
                ctx_ok(*t), m == rows@.len(), i <= m, np == t.c.np, sv == t.sv@, ps == t.ps@, kb == t.bdict.keys(),
                kt == t.tdict.keys(), szl == t.szl@, plan == t.plan,
                forall|j: int| 0 <= j < rows@.len() ==> (#[trigger] rows@[j]) < np,
                entries_valid(reg, 0, np as int, kb, kt, szl, plan, sv, ps),
                rows_done(rows@, reg, kb, kt, szl, plan, sv, ps, i as int),
            decreases m - i,
        {
            let a = rows[i] as usize;
            proof { assert(rows@[i as int] < np); }
            let ghost r0 = reg;
            match classify(t, a) {
                RowClass::Emit(code) => {
                    emit(t, &mut reg, a, code, Ghost(0int), Ghost(np as int));
                },
                RowClass::Skip => {},
                RowClass::Miss => { return None; },
            }
            proof {
                assert forall|j: int| 0 <= j < i + 1 implies ({
                    let b = #[trigger] rows@[j] as int;
                    &&& !missed(kb, kt, sv, ps, b)
                    &&& part_ok(sv, ps, b) ==> row_held(reg, kb, kt, szl, plan, sv, b)
                }) by {
                    let b = rows@[j] as int;
                    if j < i && part_ok(sv, ps, b) {
                        assert(row_held(r0, kb, kt, szl, plan, sv, b));
                        assert(b < np);
                        assert(0 <= plan_part(plan, p_keys(sv)[b]) < plan.count);
                    }
                }
            }
            i = i + 1;
        }
        Some(reg)
    }
}

/// The missed rows of every part task, classified in parallel with the dictionaries of `ctx`: one region list per
/// task. `None` when a row is still missed.
pub fn classify_par(ctx: &Arc<PartCtx>, outs: &Vec<PartOut>, dispatch: &mut Dispatch) -> (r: Option<Vec<Regions>>)
    requires
        ctx_ok(**ctx),
        forall|t: int, i: int| 0 <= t < outs@.len() && 0 <= i < outs@[t].misses@.len()
            ==> (#[trigger] outs@[t].misses@[i]) < ctx.c.np,
    ensures
        r matches Some(ex) ==> {
            let c = **ctx;
            &&& forall|w: int| 0 <= w < ex@.len() ==> entries_valid(#[trigger] ex@[w], 0, c.c.np as int, c.bdict.keys(),
                c.tdict.keys(), c.szl@, c.plan, c.sv@, c.ps@)
            &&& forall|t: int, i: int| 0 <= t < outs@.len() && 0 <= i < outs@[t].misses@.len() ==> misses_cov(ex@,
                c.bdict.keys(), c.tdict.keys(), c.szl@, c.plan, c.sv@, c.ps@, #[trigger] outs@[t].misses@[i] as int)
        },
{
    let ghost (kb, kt, szl, plan, sv, ps) = (ctx.bdict.keys(), ctx.tdict.keys(), ctx.szl@, ctx.plan, ctx.sv@, ctx.ps@);
    let n = outs.len();
    let mut tasks: Vec<ClassifyTask> = Vec::new();
    let mut t: usize = 0;
    while t < n
        invariant
            n == outs@.len(), t <= n, tasks@.len() == t, ctx_ok(**ctx),
            forall|t2: int, i: int| 0 <= t2 < outs@.len() && 0 <= i < outs@[t2].misses@.len()
                ==> (#[trigger] outs@[t2].misses@[i]) < ctx.c.np,
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).pre() && tasks@[j].ctx == *ctx
                && tasks@[j].rows@ == outs@[j].misses@,
        decreases n - t,
    {
        let rows = copy_u32(&outs[t].misses);
        proof {
            assert forall|i: int| 0 <= i < rows@.len() implies (#[trigger] rows@[i]) < ctx.c.np by {
                assert(outs@[t as int].misses@[i] < ctx.c.np);
            }
        }
        tasks.push(ClassifyTask { ctx: ctx.clone(), rows });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs2 = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut ex: Vec<Regions> = Vec::new();
    let mut outs2 = outs2;
    let ghost ov = outs2@;
    let mut t: usize = 0;
    while t < n
        invariant
            n == outs@.len(), n == ov.len(), t <= n, outs2@ == ov.skip(t as int), ex@.len() == t,
            forall|j: int| 0 <= j < n ==> #[trigger] tv[j].post(ov[j]) && tv[j].ctx == *ctx && tv[j].rows@ == outs@[j].misses@,
            forall|j: int| 0 <= j < t ==> ov[j] == Some(#[trigger] ex@[j]),
        decreases n - t,
    {
        let o = outs2.remove(0);
        proof { assert(o == ov[t as int]); assert(ov.skip(t as int).remove(0) =~= ov.skip(t + 1)); }
        match o {
            Some(reg) => { ex.push(reg); },
            None => { return None; },
        }
        t = t + 1;
    }
    proof {
        assert forall|w: int| 0 <= w < ex@.len() implies entries_valid(#[trigger] ex@[w], 0, ctx.c.np as int, kb, kt, szl, plan, sv, ps) by {
            assert(tv[w].post(ov[w]));
        }
        assert forall|t2: int, i: int| 0 <= t2 < outs@.len() && 0 <= i < outs@[t2].misses@.len()
            implies misses_cov(ex@, kb, kt, szl, plan, sv, ps, #[trigger] outs@[t2].misses@[i] as int) by {
            assert(tv[t2].post(ov[t2]));
            assert(ov[t2] == Some(ex@[t2]));
            assert(tv[t2].rows@[i] == outs@[t2].misses@[i]);
            let a = outs@[t2].misses@[i] as int;
            if part_ok(sv, ps, a) {
                assert(row_held(ex@[t2], kb, kt, szl, plan, sv, a));
            }
        }
    }
    Some(ex)
}

/// `nq` buckets of rows below `np`.
pub open spec fn rows_in(b: Seq<Vec<u32>>, nq: int, np: int) -> bool {
    &&& b.len() == nq
    &&& forall|q: int, i: int| 0 <= q < nq && 0 <= i < b[q]@.len() ==> (#[trigger] b[q]@[i]) < np
}

/// Files part row `a`, a miss, under the bucket (`bucket_of` the hash) of each of its values that the dictionaries
/// lack: the brand in `bb`, the type in `tb`. The part task calls it while the row's values are in the cache.
pub fn split_row(t: &PartCtx, a: u32, nq: usize, bb: &mut Vec<Vec<u32>>, tb: &mut Vec<Vec<u32>>)
    requires
        ctx_ok(*t), (a as int) < t.c.np, 1 <= nq <= 1024,
        rows_in(old(bb)@, nq as int, t.c.np as int), rows_in(old(tb)@, nq as int, t.c.np as int),
    ensures rows_in(final(bb)@, nq as int, t.c.np as int), rows_in(final(tb)@, nq as int, t.c.np as int),
{
    let np = t.c.np;
    let (x, y) = trange(&t.c.brand, a as usize, Ghost(np as int));
    let h = hash_exec(t.c.brand.bytes, x, y);
    if t.bdict.find_h(t.c.brand.bytes, x, y, h) == ABSENT {
        let q = bucket_of(h, nq);
        let ghost b0 = bb@;
        bb[q].push(a);
        proof {
            assert forall|q2: int, j: int| 0 <= q2 < nq && 0 <= j < bb@[q2]@.len() implies (#[trigger] bb@[q2]@[j]) < np by {
                if q2 != q { assert(bb@[q2] == b0[q2]); } else if j < b0[q2]@.len() { assert(bb@[q2]@[j] == b0[q2]@[j]); }
            }
        }
    }
    let (x, y) = trange(&t.c.ptype, a as usize, Ghost(np as int));
    let h = hash_exec(t.c.ptype.bytes, x, y);
    if t.tdict.find_h(t.c.ptype.bytes, x, y, h) == ABSENT {
        let q = bucket_of(h, nq);
        let ghost b0 = tb@;
        tb[q].push(a);
        proof {
            assert forall|q2: int, j: int| 0 <= q2 < nq && 0 <= j < tb@[q2]@.len() implies (#[trigger] tb@[q2]@[j]) < np by {
                if q2 != q { assert(tb@[q2] == b0[q2]); } else if j < b0[q2]@.len() { assert(tb@[q2]@[j] == b0[q2]@[j]); }
            }
        }
    }
}

/// The buckets of every part task.
pub open spec fn parts_ok(parts: Seq<(Vec<Vec<u32>>, Vec<Vec<u32>>)>, nq: int, np: int) -> bool {
    forall|t: int| 0 <= t < parts.len() ==> rows_in((#[trigger] parts[t]).0@, nq, np) && rows_in(parts[t].1@, nq, np)
}

/// The flag of a brand (`$1`) or of a type (`LIKE $2`).
pub open spec fn bflag(ps: Seq<Literal>) -> spec_fn(Seq<u8>) -> bool {
    |k: Seq<u8>| k == brand_lit(ps)
}

pub open spec fn tflag(ps: Seq<Literal>) -> spec_fn(Seq<u8>) -> bool {
    |k: Seq<u8>| like_res(k, pat_lit(ps)) == Ok::<Val, SqlError>(Val::Bool(true))
}

pub open spec fn col_flag(brand: bool, ps: Seq<Literal>) -> spec_fn(Seq<u8>) -> bool {
    if brand { bflag(ps) } else { tflag(ps) }
}

/// The sampled dictionary of a column.
pub open spec fn col_base(t: PartCtx, brand: bool) -> TextDict {
    if brand { *t.bdict.base } else { *t.tdict.base }
}

/// A segment of bucket `q` of `nq`: its keys are new to `base`, with flags `f` by `p`.
pub open spec fn seg_ok(d: TextDict, f: Seq<bool>, base: TextDict, q: int, nq: int, p: spec_fn(Seq<u8>) -> bool) -> bool {
    &&& d.wf()
    &&& forall|i: int| 0 <= i < d.n() ==> new_key(base, #[trigger] d.key(i), q, nq)
    &&& flags_by(d.keys(), f, p)
}

/// The brands (types) of bucket `q` of every part task that the sampled dictionary lacks, in a dictionary of its
/// own, with their flags.
pub struct DedupTask {
    pub ctx: Arc<PartCtx>,
    pub parts: Arc<Vec<(Vec<Vec<u32>>, Vec<Vec<u32>>)>>,
    pub nq: usize,
    pub q: usize,
    pub brand: bool,
    pub lit: &'static [u8],
}

impl WorkerTask for DedupTask {
    type Output = Option<(TextDict, Vec<bool>)>;

    open spec fn pre(&self) -> bool {
        &&& ctx_ok(*self.ctx) && self.q < self.nq
        &&& parts_ok(self.parts@, self.nq as int, self.ctx.c.np as int)
        &&& self.brand ==> self.lit@ == brand_lit(self.ctx.ps@)
        &&& !self.brand ==> self.lit@ == pat_lit(self.ctx.ps@)
    }

    open spec fn post(&self, out: Option<(TextDict, Vec<bool>)>) -> bool {
        out matches Some((d, f)) ==> seg_ok(d, f@, col_base(*self.ctx, self.brand), self.q as int, self.nq as int,
            col_flag(self.brand, self.ctx.ps@))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 1)
    }

    fn run(self) -> (out: Option<(TextDict, Vec<bool>)>) {
        let DedupTask { ctx, parts, nq, q, brand, lit } = self;
        let t: &PartCtx = &*ctx;
        let ghost ps = t.ps@;
        let np = t.c.np;
        let col = if brand { t.c.brand } else { t.c.ptype };
        let base: &TextDict = if brand { &*t.bdict.base } else { &*t.tdict.base };
        proof { assert(tcol_wf(col, np as int)); assert(*base == col_base(*t, brand)); }
        let mut d = TextDict::new(1023);
        let n = parts.len();
        let mut w: usize = 0;
        while w < n
            invariant
                ctx_ok(*t), np == t.c.np, n == parts@.len(), w <= n, q < nq, d.wf(), tcol_wf(col, np as int),
                parts_ok(parts@, nq as int, np as int), base.wf(),
                forall|i: int| 0 <= i < d.n() ==> new_key(*base, #[trigger] d.key(i), q as int, nq as int),
            decreases n - w,
        {
            let rows = if brand { &parts[w].0[q] } else { &parts[w].1[q] };
            proof { assert(rows_in(parts@[w as int].0@, nq as int, np as int) && rows_in(parts@[w as int].1@, nq as int, np as int)); }
            let m = rows.len();
            let mut i: usize = 0;
            while i < m
                invariant
                    m == rows@.len(), i <= m, d.wf(), tcol_wf(col, np as int), base.wf(), q < nq,
                    forall|j: int| 0 <= j < rows@.len() ==> (#[trigger] rows@[j]) < np,
                    forall|i: int| 0 <= i < d.n() ==> new_key(*base, #[trigger] d.key(i), q as int, nq as int),
                decreases m - i,
            {
                let a = rows[i] as usize;
                let (x, y) = trange(&col, a, Ghost(np as int));
                let h = hash_exec(col.bytes, x, y);
                if bucket_of(h, nq) == q {
                    let bm = base.mask;
                    if base.find_at(col.bytes, x, y, (h as usize) & bm) == ABSENT {
                        let ghost s = col.bytes@.subrange(x as int, y as int);
                        let ghost d0 = d;
                        if !dict_id(&mut d, col.bytes, x, y) {
                            return None;
                        }
                        proof {
                            assert(new_key(*base, s, q as int, nq as int));
                            assert forall|k: int| 0 <= k < d.n() implies new_key(*base, #[trigger] d.key(k), q as int, nq as int) by {
                                assert(d.keys()[k] == d.key(k));
                                if k < d0.n() {
                                    assert(d0.keys()[k] == d0.key(k));
                                    assert(d.keys()[k] == d0.keys()[k]);
                                } else {
                                    assert(d.keys() == d0.keys().push(s));
                                    assert(d.keys()[k] == s);
                                }
                            }
                        }
                    }
                }
                i = i + 1;
            }
            w = w + 1;
        }
        let mut f: Vec<bool> = Vec::new();
        if brand {
            extend_brand_flags(&d, lit, &mut f);
        } else {
            extend_type_flags(&d, lit, &mut f);
        }
        proof {
            assert forall|i: int| 0 <= i < d.keys().len() implies #[trigger] f@[i] == col_flag(brand, ps)(d.keys()[i]) by {}
        }
        Some((d, f))
    }
}

/// The dictionaries of `ctx` (without segments) completed with the values of every part task's missed rows: the
/// rows are split by hash into `nq` buckets by the part tasks (`parts`), collected per bucket in parallel, then
/// linked here as segments; with their flags. `None` when a dictionary cannot hold its values or the types pass the
/// type-id limit.
pub fn complete_misses(ctx: &Arc<PartCtx>, parts: Vec<(Vec<Vec<u32>>, Vec<Vec<u32>>)>, nq: usize, workers: usize,
    dispatch: &mut Dispatch, p0: &'static [u8], p1: &'static [u8]) -> (r: Option<(MultiDict, MultiDict, Vec<bool>, Vec<bool>)>)
    requires
        ctx_ok(**ctx), 1 <= workers <= MAX_WORKERS, ctx.bdict.segs@.len() == 0, ctx.tdict.segs@.len() == 0,
        p0@ == brand_lit(ctx.ps@), p1@ == pat_lit(ctx.ps@),
        1 <= nq <= 1024, parts_ok(parts@, nq as int, ctx.c.np as int),
    ensures
        r matches Some((bd, td, bs, ts)) ==> bd.wf() && td.wf() && td.n() < TID_LIMIT
            && prefix_of(ctx.bdict.keys(), bd.keys()) && prefix_of(ctx.tdict.keys(), td.keys())
            && flags_ok(bd.keys(), td.keys(), bs@, ts@, ctx.ps@),
{
    let ghost ps = ctx.ps@;
    let parts = Arc::new(parts);
    let mut dt: Vec<DedupTask> = Vec::new();
    let mut k: usize = 0;
    while k < 2 * nq
        invariant
            k <= 2 * nq, dt@.len() == k, ctx_ok(**ctx), 1 <= nq <= 1024, 1 <= workers <= MAX_WORKERS,
            parts_ok(parts@, nq as int, ctx.c.np as int), p0@ == brand_lit(ctx.ps@), p1@ == pat_lit(ctx.ps@),
            forall|j: int| 0 <= j < k ==> (#[trigger] dt@[j]).pre() && dt@[j].ctx == *ctx && dt@[j].nq == nq
                && dt@[j].q == j / 2 && dt@[j].brand == (j % 2 == 0),
        decreases 2 * nq - k,
    {
        let brand = k % 2 == 0;
        dt.push(DedupTask { ctx: ctx.clone(), parts: parts.clone(), nq, q: k / 2, brand, lit: if brand { p0 } else { p1 } });
        k = k + 1;
    }
    let ghost dv = dt@;
    let locals = match fork_join(dispatch, dt) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    // The segments in bucket order.
    let ghost bbase = ctx.bdict.base_view();
    let ghost tbase = ctx.tdict.base_view();
    let mut bsegs: Vec<TextDict> = Vec::new();
    let mut tsegs: Vec<TextDict> = Vec::new();
    let mut bfl: Vec<Vec<bool>> = Vec::new();
    let mut tfl: Vec<Vec<bool>> = Vec::new();
    let ghost lv = locals@;
    let mut locals = locals;
    let mut k: usize = 0;
    while k < 2 * nq
        invariant
            k <= 2 * nq, lv.len() == 2 * nq, dv.len() == 2 * nq, locals@ == lv.skip(k as int), k % 2 == 0,
            1 <= nq <= 1024, 1 <= workers <= MAX_WORKERS,
            bsegs@.len() == k / 2, tsegs@.len() == k / 2, bfl@.len() == k / 2, tfl@.len() == k / 2,
            bbase == ctx.bdict.base_view(), tbase == ctx.tdict.base_view(), ps == ctx.ps@,
            forall|j: int| 0 <= j < 2 * nq ==> #[trigger] dv[j].post(lv[j]),
            forall|j: int| 0 <= j < 2 * nq ==> (#[trigger] dv[j]).ctx == *ctx && dv[j].nq == nq && dv[j].q == j / 2
                && dv[j].brand == (j % 2 == 0),
            forall|x: int| 0 <= x < bsegs@.len() ==> seg_ok(#[trigger] bsegs@[x], bfl@[x]@, bbase, x, nq as int, bflag(ps)),
            forall|x: int| 0 <= x < tsegs@.len() ==> seg_ok(#[trigger] tsegs@[x], tfl@[x]@, tbase, x, nq as int, tflag(ps)),
        decreases 2 * nq - k,
    {
        proof { assert(k + 2 <= 2 * nq) by (nonlinear_arith) requires k % 2 == 0, k < 2 * nq; }
        let ob = locals.remove(0);
        let ot = locals.remove(0);
        proof {
            assert(ob == lv[k as int]);
            assert(ot == lv[k + 1]);
            assert(lv.skip(k as int).remove(0).remove(0) =~= lv.skip(k + 2));
            assert(dv[k as int].post(lv[k as int]));
            assert(dv[k + 1].post(lv[k + 1]));
            assert((k + 1) / 2 == k / 2) by (nonlinear_arith) requires k % 2 == 0;
            assert((k + 1) % 2 == 1) by (nonlinear_arith) requires k % 2 == 0;
            assert(dv[k + 1].q == k / 2 && !dv[k + 1].brand);
        }
        match (ob, ot) {
            (Some((db, fb)), Some((dt2, ft))) => {
                proof {
                    assert(ot == Some((dt2, ft)));
                    assert(dv[k + 1].post(Some((dt2, ft))));
                    assert(seg_ok(dt2, ft@, col_base(*dv[k + 1].ctx, dv[k + 1].brand), dv[k + 1].q as int, dv[k + 1].nq as int,
                        col_flag(dv[k + 1].brand, dv[k + 1].ctx.ps@)));
                    assert(dv[k + 1].ctx.ps@ == ps);
                    assert(col_base(*dv[k + 1].ctx, false) == tbase);
                    assert(col_flag(false, ps) == tflag(ps));
                    assert(seg_ok(dt2, ft@, tbase, (k / 2) as int, nq as int, tflag(ps)));
                }
                bsegs.push(db);
                bfl.push(fb);
                tsegs.push(dt2);
                tfl.push(ft);
            },
            _ => { return None; },
        }
        k = k + 2;
    }
    let bd = match MultiDict::with_segs(ctx.bdict.base.clone(), bsegs) {
        Some(m) => m,
        None => { return None; },
    };
    let td = match MultiDict::with_segs(ctx.tdict.base.clone(), tsegs) {
        Some(m) => m,
        None => { return None; },
    };
    if td.count() >= TID_LIMIT {
        return None;
    }
    proof {
        assert(ctx.bdict.keys() =~= bbase.keys());
        assert(ctx.tdict.keys() =~= tbase.keys());
        assert(flags_by(bbase.keys(), ctx.bskip@, bflag(ps)));
        assert(flags_by(tbase.keys(), ctx.tskip@, tflag(ps)));
    }
    let bs = cat_flags(&ctx.bskip, bfl, &bd, Ghost(bflag(ps)));
    let ts = cat_flags(&ctx.tskip, tfl, &td, Ghost(tflag(ps)));
    proof {
        assert(bd.keys().take(bbase.keys().len() as int) =~= bbase.keys());
        assert(td.keys().take(tbase.keys().len() as int) =~= tbase.keys());
        assert forall|i: int| 0 <= i < bd.keys().len() implies #[trigger] bs@[i] == (bd.keys()[i] == brand_lit(ps)) by {
            assert(bs@[i] == bflag(ps)(bd.keys()[i]));
        }
        assert forall|i: int| 0 <= i < td.keys().len() implies #[trigger] ts@[i]
            == (like_res(td.keys()[i], pat_lit(ps)) == Ok::<Val, SqlError>(Val::Bool(true))) by {
            assert(ts@[i] == tflag(ps)(td.keys()[i]));
        }
    }
    Some((bd, td, bs, ts))
}

} // verus!
