//! The general path on the calling thread. It assumes no order, no key density and no value range of the data; a
//! property it finds (a dense key range) only selects a layout of an index.
//!
//! 1. no part type fails `LIKE $2` (the caller checks it: `no_dangling_exec`, else `typecheck::first_type_err`);
//! 2. the excluded suppliers (`supp`) and the range of the part keys (`keyrange`);
//! 3. the dictionaries of brands and types from a sample (`dicts`), the part pass (`parts`), and the rows the
//!    dictionaries missed: the part tasks file them by the hash bucket of the missing value, the values are
//!    collected per bucket by parallel tasks and linked to the sampled dictionaries as segments
//!    (`misses::complete_misses`, `common::multi_dict`), then the rows are classified
//!    again in parallel tasks (`misses::classify_par`); the keys go into one list for sorting and output;
//! 4. the part index: key of a qualifying part -> group id (`build_part_index`, `pindex`), and the dense supplier
//!    ids with the bit set of the excluded ones (`build_sids`);
//! 5. the join (`join`), the distinct counts per group bucket (`counts`), and the sorted output (`output`), linked to
//!    the statement's groups by `sem_link`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::Literal;
use crate::spec::chars::chars;
use crate::spec::fns::like::*;
use crate::bridge::fns::like::{no_dangling, lemma_like_mt_std};
use crate::query::param_domain;
use crate::exec::chars::chars_exec;
use crate::exec::fns::like::*;
use crate::gendb_params::Params;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::results::{ResultColumns, columns_wf, columns_view};
use crate::gendb_entry::bound_db;
use crate::query::query_spec_at;
use crate::spec::order::ordered_ok;
use crate::agent::model::*;
use crate::agent::cols::*;
use crate::agent::sem_sub::{like_res, excluded};
use crate::agent::sem_row::*;
use crate::agent::sem_result::*;
use crate::agent::sem_link::*;
use crate::agent::parts::*;
use crate::agent::dicts::*;
use crate::agent::misses::{misses_cov, classify_par, complete_misses, parts_ok, rows_in};
use crate::agent::pindex::*;
use crate::agent::join::*;
use crate::agent::counts::*;
use crate::agent::keyrange::{key_range, key_seed};
use crate::agent::supp::{SuppResult, supp_pass, copy_bytes, supp_result_ok, has_key, rows_of};
use crate::agent::output::{build_output, tables_ok, grow, pres_part, views_ok, gt_tab};
use crate::agent::gids::*;
use crate::agent::common::like_two::{lemma_escape_backslash, backslash_char};
use crate::agent::common::text_dict::*;
use crate::agent::common::multi_dict::*;
use crate::agent::common::split::*;
use crate::agent::common::bitset::*;
use crate::agent::common::int_map::*;
use crate::agent::common::key_index::*;
use crate::agent::common::key_group::*;
use crate::agent::common::ranks::{distinct_texts, distinct_ints, text_order, ord_ok};

verus! {

/// Group ids are below this bound.
pub const GID_LIMIT: usize = 0x8000_0000;

/// The general path's outcome: the answer columns, a fallback request (an input it does not handle), or a worker
/// failure.
pub enum FastOut {
    Done(ResultColumns),
    Fallback,
    Failed(WorkerFailure),
}

// ------------------------------------------------------------------------------------------------ the pattern

/// `LIKE pat` (backslash escape) is a boolean on every text.
pub open spec fn like_total(pat: Seq<u8>) -> bool {
    forall|s: Seq<u8>| #[trigger] like_res(s, pat) is Ok
}

/// `p` has no dangling escape, so `LIKE p` never fails.
pub fn no_dangling_exec(p: &[u8]) -> (r: bool)
    ensures r ==> like_total(p@),
{
    let pv = copy_bytes(p, 0, p.len());
    let pc = chars_exec(&pv);
    let escv: Vec<u8> = vec![92u8];
    let ghost ev = escv@;
    let esc: Option<Vec<u8>> = Some(escv);
    let toks = like_tokens_exec(&pc, &esc);
    let mut i: usize = 0;
    while i < toks.len()
        invariant i <= toks@.len(), forall|j: int| 0 <= j < i ==> !(view_tok(#[trigger] toks@[j]) is Dangling),
        decreases toks@.len() - i,
    {
        match &toks[i] {
            ETok::Dangling => { return false; },
            _ => {},
        }
        i = i + 1;
    }
    proof {
        lemma_escape_backslash();
        assert(p@.subrange(0, p@.len() as int) =~= p@);
        assert(ev =~= backslash_char());
        let tk = like_tokens(chars(p@), Some(backslash_char()), 0);
        assert(view_toks(toks@) == tk);
        assert forall|k: int| 0 <= k < tk.len() implies !(#[trigger] tk[k] is Dangling) by {
            assert(tk[k] == view_tok(toks@[k]));
        }
        assert(no_dangling(tk));
        assert forall|s: Seq<u8>| #[trigger] like_res(s, p@) is Ok by {
            lemma_like_mt_std(chars(s), tk);
        }
    }
    true
}

// ------------------------------------------------------------------------------------------------ helpers

// ------------------------------------------------------------------------------------------------ buckets

/// The bucket of a group id is its id shifted right by `s`; a bucket's ids are `b << s ..` (`2^s` of them).
pub proof fn lemma_bucket_range(g: u64, b: u64, s: u64)
    requires s < 32, g < 0x1_0000_0000,
    ensures (g >> s) == b ==> (b << s) <= g && g - (b << s) < (1u64 << s),
{
    assert((g >> s) == b ==> (b << s) <= g && g - (b << s) < (1u64 << s)) by (bit_vector) requires s < 32, g < 0x1_0000_0000;
}

pub proof fn lemma_bucket_of(g: u64, b: u64, s: u64)
    requires s < 32, g < 0x1_0000_0000, b < 0x1_0000_0000, (b << s) <= g, g - (b << s) < (1u64 << s),
    ensures g >> s == b,
{
    assert(g >> s == b) by (bit_vector) requires s < 32, g < 0x1_0000_0000, b < 0x1_0000_0000, (b << s) <= g, g - (b << s) < (1u64 << s);
}

pub proof fn lemma_shift_mono(g1: u64, g2: u64, s: u64)
    requires s < 32, g1 <= g2,
    ensures g1 >> s <= g2 >> s,
{
    assert(g1 >> s <= g2 >> s) by (bit_vector) requires s < 32, g1 <= g2;
}

/// The shift `s` and number of buckets for `cg` group ids and `workers` workers: at most `workers` buckets (a count
/// task's work depends on its entries, not on the width of its bucket).
pub fn bucket_params(cg: usize, workers: usize) -> (r: (u32, usize))
    requires 1 <= cg <= GID_LIMIT, 1 <= workers,
    ensures
        r.0 < 32, 1 <= r.1 <= 0x8000_0000,
        r.1 as int == ((cg - 1) as u64 >> r.0 as u64) + 1,
        forall|g: int| 0 <= g < cg ==> #[trigger] bucket(g, r.0 as int) < r.1,
{
    let top = (cg - 1) as u64;
    let mut s: u32 = 0;
    while s < 31 && (top >> (s as u64)) >= workers as u64
        invariant s <= 31, top < 0x8000_0000,
        decreases 31 - s,
    {
        proof { lemma_shift_mono(0, top, s as u64); }
        s = s + 1;
    }
    proof {
        let x = top >> (s as u64);
        assert(x <= top) by (bit_vector) requires x == top >> (s as u64), (s as u64) < 32;
    }
    let nb = ((top >> (s as u64)) + 1) as usize;
    proof {
        assert forall|g: int| 0 <= g < cg implies #[trigger] bucket(g, s as int) < nb by {
            lemma_shift_mono(g as u64, top, s as u64);
        }
    }
    (s, nb)
}

// ------------------------------------------------------------------------------------------------ excluded keys
/// Bit `d` is set exactly for the offsets of the keys `ek[..n]`.
pub open spec fn bits_are(eb: Seq<u64>, ek: Seq<i64>, n: int, smin: int) -> bool {
    forall|d: int| #[trigger] in_bits(eb, d) ==> (bit_at(eb, d) <==> exists|x: int| 0 <= x < n && ek[x] - smin == d)
}

/// The bit set of the offsets `k - smin` of the keys `ek` (`nw` words).
pub fn excl_bits(ek: &Vec<i64>, smin: i64, nw: usize) -> (eb: Vec<u64>)
    requires forall|x: int| 0 <= x < ek@.len() ==> smin <= #[trigger] ek@[x] && (ek@[x] - smin) / 64 < nw,
    ensures eb@.len() == nw, bits_are(eb@, ek@, ek@.len() as int, smin as int),
{
    let mut eb: Vec<u64> = vec![0u64; nw];
    proof {
        assert forall|d: int| #[trigger] in_bits(eb@, d) implies (bit_at(eb@, d) <==> exists|x: int| 0 <= x < 0 && ek@[x] - smin == d) by {
            let w = eb@[d / 64];
            assert(w == 0u64);
            let sh = (d % 64) as u64;
            assert((w >> sh) & 1u64 == 0u64) by (bit_vector) requires w == 0u64;
        }
    }
    let mut i: usize = 0;
    while i < ek.len()
        invariant
            i <= ek@.len(), eb@.len() == nw,
            forall|x: int| 0 <= x < ek@.len() ==> smin <= #[trigger] ek@[x] && (ek@[x] - smin) / 64 < nw,
            bits_are(eb@, ek@, i as int, smin as int),
        decreases ek@.len() - i,
    {
        let k = ek[i];
        let o = (k as i128 - smin as i128) as u64;
        proof { assert(in_bits(eb@, o as int)); }
        let ghost e0 = eb@;
        let _ = test_set(&mut eb, o);
        proof {
            assert forall|d: int| #[trigger] in_bits(eb@, d) implies (bit_at(eb@, d) <==> exists|x: int| 0 <= x < i + 1 && ek@[x] - smin == d) by {
                assert(in_bits(e0, d));
                if d == o as int {
                    assert(ek@[i as int] - smin == d);
                } else {
                    assert(bit_at(eb@, d) == bit_at(e0, d));
                    if exists|x: int| 0 <= x < i + 1 && ek@[x] - smin == d {
                        let x = choose|x: int| 0 <= x < i + 1 && ek@[x] - smin == d;
                        assert(x != i);
                    }
                }
            }
        }
        i = i + 1;
    }
    eb
}


/// The keys of a dictionary are distinct texts.
proof fn lemma_dict_distinct(d: &MultiDict)
    requires d.wf(),
    ensures distinct_texts(d.keys()), distinct_keys(d.keys()),
{
    d.lemma_keys_distinct();
    assert forall|i: int, j: int| 0 <= i < d.keys().len() && 0 <= j < d.keys().len() && i != j implies d.keys()[i] != d.keys()[j] by {
        if i > j { assert(d.keys()[j] != d.keys()[i]); }
    }
}

/// The partitions of an index of at most `n` keys: four per worker (one for one worker), and at least one per 2^20
/// keys, so that no partition's map outgrows its home slots (`map_mask`) whatever the worker count.
fn index_parts(workers: usize, n: usize) -> (r: usize)
    requires 1 <= workers <= MAX_WORKERS,
    ensures 1 <= r <= 0x1_0000,
{
    let w = if workers == 1 { 1 } else { 4 * workers };
    let m = n / 0x10_0000 + 1;
    let m = if m > 0x1_0000 { 0x1_0000 } else { m };
    if m > w { m } else { w }
}

/// The task count for `workers` workers: about `k` tasks per worker.
fn task_count(workers: usize, k: usize) -> (r: usize)
    requires 1 <= workers <= MAX_WORKERS, 1 <= k <= 16,
    ensures 1 <= r <= 1024,
{
    if workers == 1 { 1 } else { workers * k }
}

// ------------------------------------------------------------------------------------------------ the part pass

/// The part tasks' results over the ranges `rs` of part rows, with dictionaries `kb`, `kt`.
pub open spec fn pass_ok(outs: Seq<PartOut>, rs: Seq<(usize, usize)>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>,
    plan: Plan, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& covers(rs, part_n(sv) as int) && outs.len() == rs.len()
    &&& forall|t: int| 0 <= t < rs.len() ==> (#[trigger] outs[t]).lo == rs[t].0 && outs[t].hi == rs[t].1
        && regions_ok(outs[t].reg, rs[t].0 as int, rs[t].1 as int, kb, kt, szl, plan, sv, ps)
        && misses_ok(outs[t].misses@, rs[t].0 as int, rs[t].1 as int, kb, kt, sv, ps)
}

/// The part pass over about two ranges per worker.
/// Also returns the tasks' missed rows by hash bucket (`nq` buckets: two per worker, and at least one per 2^24 part
/// rows, so that no bucket's dictionary outgrows its largest table, `grow_dict`).
fn run_part_pass(ctx: &Arc<PartCtx>, workers: usize, dispatch: &mut Dispatch)
    -> (r: (Vec<PartOut>, Vec<(Vec<Vec<u32>>, Vec<Vec<u32>>)>, usize, Ghost<Seq<(usize, usize)>>))
    requires ctx_ok(**ctx), ctx.c.np >= 1, 1 <= workers <= MAX_WORKERS,
    ensures
        pass_ok(r.0@, r.3@, ctx.bdict.keys(), ctx.tdict.keys(), ctx.szl@, ctx.plan, ctx.sv@, ctx.ps@),
        1 <= r.2 <= 1024, parts_ok(r.1@, r.2 as int, ctx.c.np as int),
{
    let np = ctx.c.np;
    let mb = np / 0x100_0000 + 1;
    let mb = if mb > 1024 { 1024 } else { mb };
    let nq = if mb > 2 * workers { mb } else { 2 * workers };
    let rs = split_ranges(np, task_count(workers, 2));
    let mut tasks: Vec<PartTask> = Vec::new();
    let mut t: usize = 0;
    while t < rs.len()
        invariant
            ctx_ok(**ctx), np == ctx.c.np, covers(rs@, np as int), t <= rs@.len(), tasks@.len() == t, 1 <= nq <= 1024,
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).lo == rs@[j].0 && tasks@[j].hi == rs@[j].1
                && tasks@[j].ctx == *ctx && tasks@[j].nq == nq && tasks@[j].pre(),
        decreases rs@.len() - t,
    {
        proof { lemma_in_bounds(rs@, np as int, t as int); }
        tasks.push(PartTask { lo: rs[t].0, hi: rs[t].1, nq, ctx: ctx.clone() });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let res = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return (Vec::new(), Vec::new(), 1, Ghost(Seq::empty())); },
    };
    let ghost rv = res@;
    let n = res.len();
    let mut res = res;
    let mut outs: Vec<PartOut> = Vec::new();
    let mut splits: Vec<(Vec<Vec<u32>>, Vec<Vec<u32>>)> = Vec::new();
    let mut t: usize = 0;
    while t < n
        invariant
            n == rv.len(), n == rs@.len(), tv.len() == n, t <= n, res@ == rv.skip(t as int), outs@.len() == t,
            splits@.len() == t,
            forall|j: int| 0 <= j < t ==> #[trigger] outs@[j] == rv[j].out,
            forall|j: int| 0 <= j < t ==> #[trigger] splits@[j] == rv[j].split,
        decreases n - t,
    {
        let r = res.remove(0);
        proof { assert(r == rv[t as int]); assert(rv.skip(t as int).remove(0) =~= rv.skip(t + 1)); }
        let PartRes { out, split } = r;
        outs.push(out);
        splits.push(split);
        t = t + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < rs@.len() implies (#[trigger] outs@[j]).lo == rs@[j].0 && outs@[j].hi == rs@[j].1
            && regions_ok(outs@[j].reg, rs@[j].0 as int, rs@[j].1 as int, ctx.bdict.keys(), ctx.tdict.keys(), ctx.szl@, ctx.plan, ctx.sv@, ctx.ps@)
            && misses_ok(outs@[j].misses@, rs@[j].0 as int, rs@[j].1 as int, ctx.bdict.keys(), ctx.tdict.keys(), ctx.sv@, ctx.ps@) by {
            assert(tv[j].post(rv[j]));
            assert(outs@[j] == rv[j].out);
        }
        assert forall|j: int| 0 <= j < splits@.len() implies rows_in((#[trigger] splits@[j]).0@, nq as int, np as int)
            && rows_in(splits@[j].1@, nq as int, np as int) by {
            assert(tv[j].post(rv[j]));
            assert(splits@[j] == rv[j].split);
        }
    }
    (outs, splits, nq, Ghost(rs@))
}

// ------------------------------------------------------------------------------------------------ sources of entries

/// The entry regions of all producers: every entry is that of a part row that emits (with the final dictionaries),
/// and every qualifying part row has its entry in some region.
pub open spec fn srcs_ok(srcs: Seq<Regions>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, plan: Plan, sv: StoresView,
    ps: Seq<Literal>) -> bool {
    &&& forall|w: int| 0 <= w < srcs.len() ==> entries_valid(#[trigger] srcs[w], 0, part_n(sv) as int, kb, kt, szl, plan, sv, ps)
    &&& forall|a: int| 0 <= a < part_n(sv) && #[trigger] part_ok(sv, ps, a)
        ==> exists|w: int| 0 <= w < srcs.len() && row_held(#[trigger] srcs[w], kb, kt, szl, plan, sv, a)
}

/// Grown dictionaries keep what a row that emits stands for.
proof fn lemma_emits_grow(kb0: Seq<Seq<u8>>, kt0: Seq<Seq<u8>>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>,
    sv: StoresView, ps: Seq<Literal>, a: int)
    requires prefix_of(kb0, kb), prefix_of(kt0, kt), distinct_keys(kb), distinct_keys(kt), emits(kb0, kt0, sv, ps, a),
    ensures emits(kb, kt, sv, ps, a), code_of(kb, kt, szl, sv, a) == code_of(kb0, kt0, szl, sv, a),
{
    assert(kb0.contains(p_brand(sv, a)) && kt0.contains(p_type(sv, a)));
    lemma_prefix_index(kb0, kb, p_brand(sv, a));
    lemma_prefix_index(kt0, kt, p_type(sv, a));
}

/// The entries of a part task (old dictionaries, rows `lo..hi`) are valid entries with the grown dictionaries.
proof fn lemma_valid_grow(reg: Regions, lo: int, hi: int, kb0: Seq<Seq<u8>>, kt0: Seq<Seq<u8>>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>,
    szl: Seq<i64>, plan: Plan, sv: StoresView, ps: Seq<Literal>)
    requires entries_valid(reg, lo, hi, kb0, kt0, szl, plan, sv, ps), 0 <= lo, hi <= part_n(sv),
        prefix_of(kb0, kb), prefix_of(kt0, kt), distinct_keys(kb), distinct_keys(kt),
    ensures entries_valid(reg, 0, part_n(sv) as int, kb, kt, szl, plan, sv, ps),
{
    assert forall|q: int, i: int| 0 <= q < plan.count && 0 <= i < reg.keys@[q]@.len()
        implies entry_ok(#[trigger] reg.keys@[q]@[i], reg.codes@[q]@[i], q, 0, part_n(sv) as int, kb, kt, szl, plan, sv, ps) by {
        assert(entry_ok(reg.keys@[q]@[i], reg.codes@[q]@[i], q, lo, hi, kb0, kt0, szl, plan, sv, ps));
        let a = choose|a: int| lo <= a < hi && #[trigger] p_keys(sv)[a] == reg.keys@[q]@[i] && emits(kb0, kt0, sv, ps, a)
            && reg.codes@[q]@[i] == code_of(kb0, kt0, szl, sv, a);
        lemma_emits_grow(kb0, kt0, kb, kt, szl, sv, ps, a);
        assert(p_keys(sv)[a] == reg.keys@[q]@[i]);
    }
}

/// Prefixes compose.
proof fn lemma_prefix_trans(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>, c: Seq<Seq<u8>>)
    requires prefix_of(a, b), prefix_of(b, c),
    ensures prefix_of(a, c),
{
    assert(c.take(a.len() as int) =~= c.take(b.len() as int).take(a.len() as int));
}

/// The sources: the part tasks' regions and the missed rows' region (`srcs_ok`), and the final dictionaries miss no
/// row.
proof fn lemma_srcs(outs: Seq<PartOut>, rs: Seq<(usize, usize)>, extra: Seq<Regions>, srcs: Seq<Regions>, kb0: Seq<Seq<u8>>,
    kt0: Seq<Seq<u8>>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, plan: Plan, sv: StoresView, ps: Seq<Literal>)
    requires
        pass_ok(outs, rs, kb0, kt0, szl, plan, sv, ps), prefix_of(kb0, kb), prefix_of(kt0, kt),
        distinct_keys(kb), distinct_keys(kt), plan_wf(plan), part_n(sv) < 0x1_0000_0000,
        forall|a: int| 0 <= a < part_n(sv) ==> 0 <= #[trigger] plan_part(plan, p_keys(sv)[a]),
        forall|w: int| 0 <= w < extra.len() ==> entries_valid(#[trigger] extra[w], 0, part_n(sv) as int, kb, kt, szl, plan, sv, ps),
        forall|t: int, i: int| 0 <= t < outs.len() && 0 <= i < outs[t].misses@.len()
            ==> misses_cov(extra, kb, kt, szl, plan, sv, ps, #[trigger] outs[t].misses@[i] as int),
        srcs.len() == extra.len() + outs.len(),
        forall|w: int| 0 <= w < extra.len() ==> #[trigger] srcs[w] == extra[w],
        forall|t: int| 0 <= t < outs.len() ==> #[trigger] srcs[extra.len() + t] == outs[t].reg,
    ensures srcs_ok(srcs, kb, kt, szl, plan, sv, ps), no_miss(kb, kt, sv, ps),
{
    let e = extra.len() as int;
    let np = part_n(sv) as int;
    assert forall|w: int| 0 <= w < srcs.len() implies entries_valid(#[trigger] srcs[w], 0, np, kb, kt, szl, plan, sv, ps) by {
        if w < e {
            assert(srcs[w] == extra[w]);
        } else {
            let t = w - e;
            assert(srcs[e + t] == outs[t].reg);
            lemma_in_bounds(rs, np, t);
            lemma_valid_grow(outs[t].reg, rs[t].0 as int, rs[t].1 as int, kb0, kt0, kb, kt, szl, plan, sv, ps);
        }
    }
    assert forall|a: int| 0 <= a < np implies !#[trigger] missed(kb, kt, sv, ps, a) by {
        lemma_srcs_row(outs, rs, extra, srcs, kb0, kt0, kb, kt, szl, plan, sv, ps, a);
    }
    assert forall|a: int| 0 <= a < np && #[trigger] part_ok(sv, ps, a)
        implies exists|w: int| 0 <= w < srcs.len() && row_held(#[trigger] srcs[w], kb, kt, szl, plan, sv, a) by {
        lemma_srcs_row(outs, rs, extra, srcs, kb0, kt0, kb, kt, szl, plan, sv, ps, a);
    }
}

/// One part row: the final dictionaries hold its values, and a qualifying row has its entry in some source.
proof fn lemma_srcs_row(outs: Seq<PartOut>, rs: Seq<(usize, usize)>, extra: Seq<Regions>, srcs: Seq<Regions>, kb0: Seq<Seq<u8>>,
    kt0: Seq<Seq<u8>>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, plan: Plan, sv: StoresView, ps: Seq<Literal>, a: int)
    requires
        pass_ok(outs, rs, kb0, kt0, szl, plan, sv, ps), prefix_of(kb0, kb), prefix_of(kt0, kt),
        distinct_keys(kb), distinct_keys(kt), plan_wf(plan),
        forall|t: int, i: int| 0 <= t < outs.len() && 0 <= i < outs[t].misses@.len()
            ==> misses_cov(extra, kb, kt, szl, plan, sv, ps, #[trigger] outs[t].misses@[i] as int),
        srcs.len() == extra.len() + outs.len(),
        forall|w: int| 0 <= w < extra.len() ==> #[trigger] srcs[w] == extra[w],
        forall|t: int| 0 <= t < outs.len() ==> #[trigger] srcs[extra.len() + t] == outs[t].reg,
        0 <= a < part_n(sv), part_n(sv) < 0x1_0000_0000,
    ensures
        !missed(kb, kt, sv, ps, a),
        part_ok(sv, ps, a) ==> exists|w: int| 0 <= w < srcs.len() && row_held(#[trigger] srcs[w], kb, kt, szl, plan, sv, a),
{
    let e = extra.len() as int;
    let np = part_n(sv) as int;
    lemma_covered(rs, np, a);
    let t = choose|t: int| 0 <= t < rs.len() && rs[t].0 <= a < #[trigger] rs[t].1;
    assert(outs[t].lo == rs[t].0 && outs[t].hi == rs[t].1);
    let o = outs[t];
    if missed(kb0, kt0, sv, ps, a) {
        assert(misses_ok(o.misses@, rs[t].0 as int, rs[t].1 as int, kb0, kt0, sv, ps));
        assert(o.misses@.contains(a as u32));
        let i = choose|i: int| 0 <= i < o.misses@.len() && o.misses@[i] == a as u32;
        assert(outs[t].misses@[i] as int == a);
        assert(misses_cov(extra, kb, kt, szl, plan, sv, ps, outs[t].misses@[i] as int));
        if part_ok(sv, ps, a) {
            let w = choose|w: int| 0 <= w < extra.len() && row_held(#[trigger] extra[w], kb, kt, szl, plan, sv, a);
            assert(srcs[w] == extra[w]);
            assert(row_held(srcs[w], kb, kt, szl, plan, sv, a));
        }
    } else {
        if size_match(ps, 8, p_sizes(sv)[a] as int) {
            assert(kb0.contains(p_brand(sv, a)) && kt0.contains(p_type(sv, a)));
            lemma_prefix_index(kb0, kb, p_brand(sv, a));
            lemma_prefix_index(kt0, kt, p_type(sv, a));
        }
        if part_ok(sv, ps, a) {
            assert(emits(kb0, kt0, sv, ps, a));
            assert(regions_ok(o.reg, rs[t].0 as int, rs[t].1 as int, kb0, kt0, szl, plan, sv, ps));
            assert(row_held(o.reg, kb0, kt0, szl, plan, sv, a));
            lemma_emits_grow(kb0, kt0, kb, kt, szl, sv, ps, a);
            assert(srcs[e + t] == o.reg);
            assert(row_held(srcs[e + t], kb, kt, szl, plan, sv, a));
        }
    }
}

// ------------------------------------------------------------------------------------------------ the part index

/// The part index from the sources (key, group id): one build task per partition. `None` when a map is full.
fn build_part_index(srcs: &Arc<Vec<Regions>>, plan: Plan, cg: usize, dispatch: &mut Dispatch, Ghost(kb): Ghost<Seq<Seq<u8>>>,
    Ghost(kt): Ghost<Seq<Seq<u8>>>, Ghost(szl): Ghost<Seq<i64>>, Ghost(gt): Ghost<Seq<u64>>, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: Option<KeyIndex>)
    requires
        vsrcs_ok(srcs@, kb, kt, szl, gt, plan, sv, ps), plan_wf(plan), keys_ok(sv), cg == gt.len(), cg <= GID_LIMIT,
        forall|a: int| 0 <= a < part_n(sv) ==> 0 <= #[trigger] plan_part(plan, p_keys(sv)[a]),
    ensures r matches Some(x) ==> pidx_ok(x, kb, kt, szl, gt, cg as int, sv, ps),
{
    let mut tasks: Vec<BuildTask> = Vec::new();
    let mut q: usize = 0;
    while q < plan.count
        invariant
            q <= plan.count, tasks@.len() == q, vsrcs_ok(srcs@, kb, kt, szl, gt, plan, sv, ps), plan_wf(plan), cg == gt.len(),
            cg <= GID_LIMIT,
            forall|j: int| 0 <= j < q ==> (#[trigger] tasks@[j]).q == j && tasks@[j].srcs == *srcs && tasks@[j].plan == plan
                && !tasks@[j].gids && tasks@[j].pre(),
        decreases plan.count - q,
    {
        proof {
            assert forall|w: int, i: int| 0 <= w < srcs@.len() && 0 <= i < srcs@[w].keys@[q as int]@.len()
                implies plan_part(plan, #[trigger] srcs@[w].keys@[q as int]@[i]) == q
                    && 0 <= entry_val(false, 0, 1, srcs@[w].codes@[q as int]@[i]) < NONE by {
                assert(gid_entry(srcs@[w].keys@[q as int]@[i], srcs@[w].codes@[q as int]@[i], q as int, kb, kt, szl, gt, plan, sv, ps));
            }
        }
        tasks.push(BuildTask { q, srcs: srcs.clone(), plan, gids: false, nt: 0, ns: 1 });
        q = q + 1;
    }
    let ghost tv = tasks@;
    let mut outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let ghost ov = outs@;
    let mut parts: Vec<IntMap> = Vec::new();
    let mut q: usize = 0;
    while q < plan.count
        invariant
            q <= plan.count, ov.len() == plan.count, tv.len() == plan.count, parts@.len() == q, outs@ == ov.skip(q as int),
            forall|j: int| 0 <= j < tv.len() ==> (#[trigger] tv[j]).q == j && tv[j].srcs == *srcs && tv[j].plan == plan
                && !tv[j].gids && tv[j].post(ov[j]),
            forall|j: int| 0 <= j < q ==> #[trigger] parts@[j] == ov[j].map && ov[j].ok,
        decreases plan.count - q,
    {
        let o = outs.remove(0);
        proof { assert(o == ov[q as int]); assert(ov.skip(q as int).remove(0) =~= ov.skip(q + 1)); }
        if !o.ok {
            return None;
        }
        parts.push(o.map);
        q = q + 1;
    }
    let x = KeyIndex { plan, parts };
    proof {
        assert forall|j: int| 0 <= j < plan.count implies #[trigger] build_post(srcs@, j, plan, false, 0, 1, x.parts@[j]) by {
            assert(tv[j].post(ov[j]));
        }
        lemma_pidx(srcs@, x, kb, kt, szl, gt, cg as int, sv, ps);
    }
    Some(x)
}

/// The part index built from the sources maps exactly the qualifying part keys to their group ids.
proof fn lemma_pidx(srcs: Seq<Regions>, x: KeyIndex, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cg: int,
    sv: StoresView, ps: Seq<Literal>)
    requires
        vsrcs_ok(srcs, kb, kt, szl, gt, x.plan, sv, ps), plan_wf(x.plan), cg == gt.len(),
        forall|a: int| 0 <= a < part_n(sv) ==> 0 <= #[trigger] plan_part(x.plan, p_keys(sv)[a]),
        x.parts@.len() == x.plan.count,
        forall|j: int| 0 <= j < x.plan.count ==> #[trigger] build_post(srcs, j, x.plan, false, 0, 1, x.parts@[j]),
    ensures pidx_ok(x, kb, kt, szl, gt, cg, sv, ps),
{
    let plan = x.plan;
    assert forall|j: int| 0 <= j < x.parts@.len() implies (#[trigger] x.parts@[j]).wf() by {
        assert(build_post(srcs, j, plan, false, 0, 1, x.parts@[j]));
    }
    assert forall|j: int, k: i64| 0 <= j < x.parts@.len() && #[trigger] x.parts@[j].has_key(k) implies x.part(k) == j by {
        assert(build_post(srcs, j, plan, false, 0, 1, x.parts@[j]));
    }
    assert(x.wf());
    assert forall|k: i64, v: u32| #[trigger] x.has(k, v) implies v < cg && exists|a: int| 0 <= a < part_n(sv)
        && #[trigger] p_keys(sv)[a] == k && part_ok(sv, ps, a) && v < gt.len() && gt[v as int] as int == gid_of(kb, kt, szl, sv, a) by {
        let j = x.part(k);
        assert(build_post(srcs, j, plan, false, 0, 1, x.parts@[j]));
        let (w, i) = choose|w: int, i: int| 0 <= w < srcs.len() && 0 <= i < srcs[w].keys@[j]@.len()
            && #[trigger] srcs[w].keys@[j]@[i] == k && v as int == entry_val(false, 0, 1, srcs[w].codes@[j]@[i]);
        assert(gid_entry(srcs[w].keys@[j]@[i], srcs[w].codes@[j]@[i], j, kb, kt, szl, gt, plan, sv, ps));
    }
    assert forall|a: int| 0 <= a < part_n(sv) && #[trigger] part_ok(sv, ps, a) implies x.has_key(p_keys(sv)[a]) by {
        let k = p_keys(sv)[a];
        let j = plan_part(plan, k);
        let w = choose|w: int| 0 <= w < srcs.len() && #[trigger] key_in(srcs[w], j, k);
        assert(0 <= j < plan.count);
        let i = choose|i: int| 0 <= i < srcs[w].keys@[j]@.len() && #[trigger] srcs[w].keys@[j]@[i] == k;
        assert(build_post(srcs, j, plan, false, 0, 1, x.parts@[j]));
        assert(x.parts@[j].has_key(srcs[w].keys@[j]@[i]));
    }
}

/// Every qualifying part row's full code is that of the group id the index gives its key.
proof fn lemma_covers(x: KeyIndex, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cg: int, sv: StoresView,
    ps: Seq<Literal>)
    requires pidx_ok(x, kb, kt, szl, gt, cg, sv, ps), keys_ok(sv),
    ensures gt_covers(sv, ps, kb, kt, szl, gt),
{
    assert forall|a: int| 0 <= a < part_n(sv) && #[trigger] part_ok(sv, ps, a)
        implies exists|g: int| 0 <= g < gt.len() && gt[g] as int == gid_of(kb, kt, szl, sv, a) by {
        let k = p_keys(sv)[a];
        assert(x.has_key(k));
        let q = x.part(k);
        let m = x.parts@[q];
        assert(m.wf());
        let v = m.lemma_has_value(k);
        assert(x.has(k, v));
        let a2 = choose|a2: int| 0 <= a2 < part_n(sv) && #[trigger] p_keys(sv)[a2] == k && part_ok(sv, ps, a2)
            && v < gt.len() && gt[v as int] as int == gid_of(kb, kt, szl, sv, a2);
        if a2 != a { assert(p_keys(sv)[a2] != p_keys(sv)[a]); }
        assert(gt[v as int] as int == gid_of(kb, kt, szl, sv, a));
    }
}

// ------------------------------------------------------------------------------------------------ supplier ids

/// The supplier ids are complete, functional and injective, and the bit set holds exactly the excluded ones.
pub open spec fn sids_all(si: SuppIds, eb: Seq<u64>, nbits: int, sv: StoresView) -> bool {
    &&& sids_ok(si, sv, nbits) && ids_ok(si, eb, sv) && sid_total(si, sv) && sid_fn(si)
    &&& eb.len() < 0x100_0000_0000_0000
}

/// Offsets from `smin`: the ids when the supplier keys span a short range.
fn offset_sids(supp: &SuppResult, span: u64, Ghost(sv): Ghost<StoresView>) -> (r: (SuppIds, Vec<u64>))
    requires supp_result_ok(*supp, sv), span == supp.smax - supp.smin + 1, 1 <= span <= 0x1_0000_0000,
    ensures sids_all(r.0, r.1@, span as int, sv),
{
    let nw = (span / 64 + 1) as usize;
    proof {
        assert forall|x: int| 0 <= x < supp.ekeys@.len() implies supp.smin <= #[trigger] supp.ekeys@[x] && (supp.ekeys@[x] - supp.smin) / 64 < nw by {
            assert(supp.smin <= supp.ekeys@[x] <= supp.smax);
        }
    }
    let eb = excl_bits(&supp.ekeys, supp.smin, nw);
    let si = SuppIds { offset: true, smin: supp.smin, sidx: KeyIndex { plan: Plan { dense: false, base: 0, span: 0, shift: 0, qmask: 0, count: 1, seed: 0 }, parts: Vec::new() } };
    proof {
        assert forall|b: int| 0 <= b < supp_n(sv) implies 0 <= #[trigger] s_keys(sv)[b] - si.smin < span by {
            assert(supp.smin <= s_keys(sv)[b] <= supp.smax);
        }
        assert forall|k: i64| #[trigger] is_supplier(sv, k as int) implies exists|d: int| sid_of(si, k, d) by {
            assert(sid_of(si, k, k - si.smin));
        }
        assert forall|k: i64, d: int| #[trigger] sid_of(si, k, d) && is_supplier(sv, k as int)
            implies 0 <= d && in_bits(eb@, d) && (bit_at(eb@, d) <==> excluded(sv, k as int)) by {
            let b = choose|b: int| 0 <= b < supp_n(sv) && s_keys(sv)[b] == k as int;
            assert(supp.smin <= s_keys(sv)[b] <= supp.smax);
            assert(in_bits(eb@, d));
            assert(bits_are(eb@, supp.ekeys@, supp.ekeys@.len() as int, supp.smin as int));
            if bit_at(eb@, d) {
                let x = choose|x: int| 0 <= x < supp.ekeys@.len() && supp.ekeys@[x] - supp.smin == d;
                assert(has_key(supp.ekeys@, k as int));
            }
            if excluded(sv, k as int) {
                assert(has_key(supp.ekeys@, k as int));
                let x = choose|x: int| 0 <= x < supp.ekeys@.len() && supp.ekeys@[x] == k as int;
                assert(supp.ekeys@[x] - supp.smin == d);
            }
        }
    }
    (si, eb)
}

/// The bits of the rows of the excluded keys (`erows`, the rows of `ekeys`).
fn row_bits(erows: &Vec<usize>, nw: usize, Ghost(ek): Ghost<Seq<i64>>, Ghost(sv): Ghost<StoresView>) -> (eb: Vec<u64>)
    requires rows_of(ek, erows@, sv), supp_n(sv) <= 64 * nw,
    ensures eb@.len() == nw,
        forall|d: int| #[trigger] in_bits(eb@, d) ==> (bit_at(eb@, d) <==> exists|x: int| 0 <= x < erows@.len() && erows@[x] == d),
{
    let mut eb: Vec<u64> = vec![0u64; nw];
    proof {
        assert forall|d: int| #[trigger] in_bits(eb@, d) implies !bit_at(eb@, d) by {
            let w = eb@[d / 64];
            assert(w == 0u64);
            let sh = (d % 64) as u64;
            assert((w >> sh) & 1u64 == 0u64) by (bit_vector) requires w == 0u64;
        }
    }
    let mut i: usize = 0;
    while i < erows.len()
        invariant
            i <= erows@.len(), eb@.len() == nw, rows_of(ek, erows@, sv), supp_n(sv) <= 64 * nw,
            forall|d: int| #[trigger] in_bits(eb@, d) ==> (bit_at(eb@, d) <==> exists|x: int| 0 <= x < i && erows@[x] == d),
        decreases erows@.len() - i,
    {
        let b = erows[i];
        let ghost e0 = eb@;
        proof { assert(in_bits(eb@, b as int)); }
        let _ = test_set(&mut eb, b as u64);
        proof {
            assert forall|d: int| #[trigger] in_bits(eb@, d) implies (bit_at(eb@, d) <==> exists|x: int| 0 <= x < i + 1 && erows@[x] == d) by {
                assert(in_bits(e0, d));
                if d == b as int {
                } else {
                    assert(bit_at(eb@, d) == bit_at(e0, d));
                    if exists|x: int| 0 <= x < i + 1 && erows@[x] == d {
                        let x = choose|x: int| 0 <= x < i + 1 && erows@[x] == d;
                        assert(x != i);
                    }
                }
            }
        }
        i = i + 1;
    }
    eb
}

/// The supplier index built from the supplier rows maps exactly the supplier keys to their rows.
proof fn lemma_sidx(rv: Seq<Regions>, rs: Seq<(usize, usize)>, sidx: KeyIndex, sv: StoresView)
    requires
        plan_wf(sidx.plan), covers(rs, supp_n(sv) as int), rv.len() == rs.len(), sidx.parts@.len() == sidx.plan.count,
        forall|j: int| 0 <= j < rv.len() ==> #[trigger] supp_regions_ok(rv[j], s_keys(sv), rs[j].0 as int, rs[j].1 as int, sidx.plan),
        forall|j: int| 0 <= j < sidx.plan.count ==> #[trigger] build_post(rv, j, sidx.plan, false, 0, 0, sidx.parts@[j]),
        forall|k: i64| i64::MIN <= k <= i64::MAX ==> 0 <= #[trigger] plan_part(sidx.plan, k),
    ensures
        sidx.wf(),
        forall|k: i64, v: u32| #[trigger] sidx.has(k, v) ==> v < supp_n(sv) && s_keys(sv)[v as int] == k,
        forall|b: int| 0 <= b < supp_n(sv) ==> sidx.has_key(#[trigger] s_keys(sv)[b]),
{
    let plan = sidx.plan;
    let ns = supp_n(sv) as int;
    assert forall|j: int| 0 <= j < sidx.parts@.len() implies (#[trigger] sidx.parts@[j]).wf() by {
        assert(build_post(rv, j, plan, false, 0, 0, sidx.parts@[j]));
    }
    assert forall|j: int, k: i64| 0 <= j < sidx.parts@.len() && #[trigger] sidx.parts@[j].has_key(k) implies sidx.part(k) == j by {
        assert(build_post(rv, j, plan, false, 0, 0, sidx.parts@[j]));
    }
    assert(sidx.wf());
    assert forall|k: i64, v: u32| #[trigger] sidx.has(k, v) implies v < supp_n(sv) && s_keys(sv)[v as int] == k by {
        let j = sidx.part(k);
        assert(build_post(rv, j, plan, false, 0, 0, sidx.parts@[j]));
        let (w, i) = choose|w: int, i: int| 0 <= w < rv.len() && 0 <= i < rv[w].keys@[j]@.len()
            && #[trigger] rv[w].keys@[j]@[i] == k && v as int == entry_val(false, 0, 0, rv[w].codes@[j]@[i]);
        assert(supp_regions_ok(rv[w], s_keys(sv), rs[w].0 as int, rs[w].1 as int, plan));
        lemma_in_bounds(rs, ns, w);
    }
    assert forall|b: int| 0 <= b < supp_n(sv) implies sidx.has_key(#[trigger] s_keys(sv)[b]) by {
        lemma_covered(rs, ns, b);
        let w = choose|w: int| 0 <= w < rs.len() && rs[w].0 <= b < #[trigger] rs[w].1;
        assert(supp_regions_ok(rv[w], s_keys(sv), rs[w].0 as int, rs[w].1 as int, plan));
        let k = s_keys(sv)[b];
        let j = plan_part(plan, k);
        assert(region_has(rv[w], j, k, b as u64));
        let i = choose|i: int| 0 <= i < rv[w].keys@[j]@.len() && #[trigger] rv[w].keys@[j]@[i] == k && rv[w].codes@[j]@[i] == b as u64;
        assert(build_post(rv, j, plan, false, 0, 0, sidx.parts@[j]));
        assert(sidx.parts@[j].has_key(rv[w].keys@[j]@[i]));
    }
}

/// Rows of the supplier index as ids: complete, functional, injective, and the bits are the excluded keys' rows.
proof fn lemma_index_ids(si: SuppIds, eb: Seq<u64>, supp: SuppResult, sv: StoresView)
    requires
        !si.offset, si.sidx.wf(), supp_result_ok(supp, sv), keys_ok(sv), supp_n(sv) < 0xFFFF_FFF0,
        eb.len() == supp_n(sv) / 64 + 1,
        forall|k: i64, v: u32| #[trigger] si.sidx.has(k, v) ==> v < supp_n(sv) && s_keys(sv)[v as int] == k,
        forall|b: int| 0 <= b < supp_n(sv) ==> si.sidx.has_key(#[trigger] s_keys(sv)[b]),
        forall|d: int| #[trigger] in_bits(eb, d) ==> (bit_at(eb, d) <==> exists|x: int| 0 <= x < supp.erows@.len() && supp.erows@[x] == d),
    ensures sids_all(si, eb, supp_n(sv) as int, sv),
{
    let sx = si.sidx;
    assert forall|k: i64| #[trigger] is_supplier(sv, k as int) implies exists|d: int| sid_of(si, k, d) by {
        let b = choose|b: int| 0 <= b < supp_n(sv) && s_keys(sv)[b] == k as int;
        assert(sx.has_key(s_keys(sv)[b]));
        let j = sx.part(k);
        let m = sx.parts@[j];
        assert(m.wf());
        let v = m.lemma_has_value(k);
        assert(sid_of(si, k, v as int));
    }
    assert forall|k: i64, d1: int, d2: int| #[trigger] sid_of(si, k, d1) && #[trigger] sid_of(si, k, d2) implies d1 == d2 by {
        sx.lemma_one_value(k, d1 as u32, d2 as u32);
    }
    assert forall|k1: i64, k2: i64, d: int| #[trigger] sid_of(si, k1, d) && #[trigger] sid_of(si, k2, d)
        && is_supplier(sv, k1 as int) && is_supplier(sv, k2 as int) implies k1 == k2 by {
        assert(s_keys(sv)[d] == k1 && s_keys(sv)[d] == k2);
    }
    assert forall|k: i64, d: int| #[trigger] sid_of(si, k, d) && is_supplier(sv, k as int)
        implies 0 <= d && in_bits(eb, d) && (bit_at(eb, d) <==> excluded(sv, k as int)) by {
        assert(d < supp_n(sv) && s_keys(sv)[d] == k);
        assert(in_bits(eb, d));
        if bit_at(eb, d) {
            let x = choose|x: int| 0 <= x < supp.erows@.len() && supp.erows@[x] == d;
            assert(s_keys(sv)[d] == supp.ekeys@[x]);
            assert(has_key(supp.ekeys@, k as int));
        }
        if excluded(sv, k as int) {
            assert(has_key(supp.ekeys@, k as int));
            let x = choose|x: int| 0 <= x < supp.ekeys@.len() && supp.ekeys@[x] == k as int;
            let b2 = supp.erows@[x] as int;
            assert(s_keys(sv)[b2] == k);
            if b2 != d { assert(s_keys(sv)[b2] != s_keys(sv)[d]); }
        }
    }
}

/// Rows from a supplier index: the ids when the supplier keys are sparse. `None` when a map is full.
fn index_sids(c: &Cols, supp: &SuppResult, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Option<(SuppIds, Vec<u64>)>)
    requires cols_ok(*c, sv), keys_ok(sv), supp_result_ok(*supp, sv), c.ns >= 1, c.ns < 0xFFFF_FFF0, 1 <= workers <= MAX_WORKERS,
    ensures r matches Some(x) ==> sids_all(x.0, x.1@, c.ns as int, sv),
{
    let nparts = index_parts(workers, c.ns);
    let sseed = key_seed(c.s_key, workers, dispatch);
    let plan = make_plan(i64::MIN, i64::MAX, 0, nparts, sseed);
    let ns = c.ns;
    let rs = split_ranges(ns, task_count(workers, 1));
    let mut ktasks: Vec<SuppKeyTask> = Vec::new();
    let mut t: usize = 0;
    while t < rs.len()
        invariant
            covers(rs@, ns as int), ns == c.ns, cols_ok(*c, sv), plan_wf(plan), t <= rs@.len(), ktasks@.len() == t,
            forall|k: i64| i64::MIN <= k <= i64::MAX ==> 0 <= #[trigger] plan_part(plan, k),
            forall|j: int| 0 <= j < t ==> (#[trigger] ktasks@[j]).lo == rs@[j].0 && ktasks@[j].hi == rs@[j].1
                && ktasks@[j].keys == c.s_key && ktasks@[j].plan == plan && ktasks@[j].pre(),
        decreases rs@.len() - t,
    {
        proof { lemma_in_bounds(rs@, ns as int, t as int); }
        ktasks.push(SuppKeyTask { lo: rs[t].0, hi: rs[t].1, keys: c.s_key, plan });
        t = t + 1;
    }
    let ghost kv = ktasks@;
    let regs = match fork_join(dispatch, ktasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let ghost rv = regs@;
    let regs = Arc::new(regs);
    proof {
        assert forall|j: int| 0 <= j < rv.len() implies #[trigger] supp_regions_ok(rv[j], s_keys(sv), rs@[j].0 as int, rs@[j].1 as int, plan) by {
            assert(kv[j].post(rv[j]));
        }
    }
    let mut btasks: Vec<BuildTask> = Vec::new();
    let mut q: usize = 0;
    while q < plan.count
        invariant
            q <= plan.count, btasks@.len() == q, plan_wf(plan), regs@ == rv, rv.len() == rs@.len(), covers(rs@, ns as int),
            ns == supp_n(sv), ns < 0xFFFF_FFF0,
            forall|j: int| 0 <= j < rv.len() ==> #[trigger] supp_regions_ok(rv[j], s_keys(sv), rs@[j].0 as int, rs@[j].1 as int, plan),
            forall|j: int| 0 <= j < q ==> (#[trigger] btasks@[j]).q == j && btasks@[j].srcs == regs && btasks@[j].plan == plan
                && !btasks@[j].gids && btasks@[j].pre(),
        decreases plan.count - q,
    {
        proof {
            assert forall|w: int, i: int| 0 <= w < rv.len() && 0 <= i < rv[w].keys@[q as int]@.len()
                implies plan_part(plan, #[trigger] rv[w].keys@[q as int]@[i]) == q
                    && 0 <= entry_val(false, 0, 0, rv[w].codes@[q as int]@[i]) < NONE by {
                assert(supp_regions_ok(rv[w], s_keys(sv), rs@[w].0 as int, rs@[w].1 as int, plan));
                lemma_in_bounds(rs@, ns as int, w);
            }
            assert forall|w: int| 0 <= w < rv.len() implies regions_wf(#[trigger] rv[w], plan.count as int) by {
                assert(supp_regions_ok(rv[w], s_keys(sv), rs@[w].0 as int, rs@[w].1 as int, plan));
            }
            assert(build_pre(rv, q as int, plan, false, 0, 0));
        }
        btasks.push(BuildTask { q, srcs: regs.clone(), plan, gids: false, nt: 0, ns: 0 });
        q = q + 1;
    }
    let ghost tv = btasks@;
    let mut outs = match fork_join(dispatch, btasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let ghost ov = outs@;
    let mut parts: Vec<IntMap> = Vec::new();
    let mut q: usize = 0;
    while q < plan.count
        invariant
            q <= plan.count, ov.len() == plan.count, tv.len() == plan.count, parts@.len() == q, outs@ == ov.skip(q as int),
            forall|j: int| 0 <= j < tv.len() ==> (#[trigger] tv[j]).q == j && tv[j].srcs == regs && tv[j].plan == plan
                && !tv[j].gids && tv[j].post(ov[j]),
            forall|j: int| 0 <= j < q ==> #[trigger] parts@[j] == ov[j].map && ov[j].ok,
        decreases plan.count - q,
    {
        let o = outs.remove(0);
        proof { assert(o == ov[q as int]); assert(ov.skip(q as int).remove(0) =~= ov.skip(q + 1)); }
        if !o.ok {
            return None;
        }
        parts.push(o.map);
        q = q + 1;
    }
    let sidx = KeyIndex { plan, parts };
    proof {
        assert forall|j: int| 0 <= j < plan.count implies #[trigger] build_post(rv, j, plan, false, 0, 0, sidx.parts@[j]) by {
            assert(tv[j].post(ov[j]));
        }
        lemma_sidx(rv, rs@, sidx, sv);
    }
    let nw = ns / 64 + 1;
    let eb = row_bits(&supp.erows, nw, Ghost(supp.ekeys@), Ghost(sv));
    let si = SuppIds { offset: false, smin: supp.smin, sidx };
    proof { lemma_index_ids(si, eb@, *supp, sv); }
    Some((si, eb))
}

/// The supplier ids: offsets when the keys span at most `4 * ns + 2^16` values (and below `2^32`), rows of a
/// supplier index otherwise. Returns the ids, the bit set of the excluded ones and the number of ids.
fn build_sids(c: &Cols, supp: &SuppResult, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Option<(SuppIds, Vec<u64>, Ghost<int>)>)
    requires cols_ok(*c, sv), keys_ok(sv), supp_result_ok(*supp, sv), c.ns >= 1, c.ns < 0xFFFF_FFF0, 1 <= workers <= MAX_WORKERS,
    ensures r matches Some(x) ==> sids_all(x.0, x.1@, x.2@, sv),
{
    let width = supp.smax as i128 - supp.smin as i128 + 1;
    proof {
        assert(supp.smin <= s_keys(sv)[0] <= supp.smax);
    }
    if width <= 4 * (c.ns as i128) + 0x1_0000 && width <= 0x1_0000_0000 {
        let span = width as u64;
        let (si, eb) = offset_sids(supp, span, Ghost(sv));
        Some((si, eb, Ghost(span as int)))
    } else {
        match index_sids(c, supp, workers, dispatch, Ghost(sv)) {
            Some((si, eb)) => Some((si, eb, Ghost(c.ns as int))),
            None => None,
        }
    }
}

// ------------------------------------------------------------------------------------------------ the join

/// The join tasks' results over the ranges `rs` of partsupp rows.
pub open spec fn joined(jo: Seq<Vec<Vec<u64>>>, rs: Seq<(usize, usize)>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>,
    si: SuppIds, cg: int, bshift: int, nbk: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& covers(rs, ps_n(sv) as int) && jo.len() == rs.len()
    &&& forall|t: int| 0 <= t < rs.len() ==> #[trigger] join_ok(jo[t]@, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps, rs[t].0 as int, rs[t].1 as int)
}

/// The join over about two ranges per worker.
fn run_join(c: &Cols, pidx: &Arc<KeyIndex>, sids: &Arc<SuppIds>, cg: usize, bshift: u32, nbk: usize, workers: usize,
    dispatch: &mut Dispatch, Ghost(nbits): Ghost<int>, Ghost(kb): Ghost<Seq<Seq<u8>>>, Ghost(kt): Ghost<Seq<Seq<u8>>>,
    Ghost(szl): Ghost<Seq<i64>>, Ghost(gt): Ghost<Seq<u64>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: (Vec<Vec<Vec<u64>>>, Ghost<Seq<(usize, usize)>>))
    requires
        join_in(*c, **pidx, **sids, kb, kt, szl, gt, cg as int, nbits, bshift as int, nbk as int, sv, ps),
        c.nq >= 1, 1 <= workers <= MAX_WORKERS,
    ensures joined(r.0@, r.1@, kb, kt, szl, gt, **sids, cg as int, bshift as int, nbk as int, sv, ps),
{
    let nq = c.nq;
    let rs = split_ranges(nq, task_count(workers, 4));
    let mut tasks: Vec<JoinTask> = Vec::new();
    let mut t: usize = 0;
    while t < rs.len()
        invariant
            nq == c.nq, covers(rs@, nq as int), t <= rs@.len(), tasks@.len() == t,
            join_in(*c, **pidx, **sids, kb, kt, szl, gt, cg as int, nbits, bshift as int, nbk as int, sv, ps),
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).lo == rs@[j].0 && tasks@[j].hi == rs@[j].1 && tasks@[j].pre()
                && tasks@[j].sids == *sids && tasks@[j].kb@ == kb && tasks@[j].kt@ == kt && tasks@[j].szl@ == szl && tasks@[j].gt@ == gt
                && tasks@[j].cg == cg && tasks@[j].bshift == bshift && tasks@[j].nbk == nbk && tasks@[j].sv@ == sv && tasks@[j].ps@ == ps,
        decreases rs@.len() - t,
    {
        proof { lemma_in_bounds(rs@, nq as int, t as int); }
        tasks.push(JoinTask { lo: rs[t].0, hi: rs[t].1, c: *c, pidx: pidx.clone(), sids: sids.clone(), cg, nbits: Ghost(nbits),
            bshift, nbk, kb: Ghost(kb), kt: Ghost(kt), szl: Ghost(szl), gt: Ghost(gt), sv: Ghost(sv), ps: Ghost(ps) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return (Vec::new(), Ghost(Seq::empty())); },
    };
    proof {
        assert forall|j: int| 0 <= j < rs@.len() implies #[trigger] join_ok(outs@[j]@, kb, kt, szl, gt, **sids, cg as int, bshift as int,
            nbk as int, sv, ps, rs@[j].0 as int, rs@[j].1 as int) by {
            assert(tv[j].post(outs@[j]));
        }
    }
    (outs, Ghost(rs@))
}

// ------------------------------------------------------------------------------------------------ the counts

/// The first id of bucket `b` and the number of ids of bucket `b` below `cg`.
pub open spec fn glo_of(b: int, bshift: int) -> int {
    ((b as u64) << (bshift as u64)) as int
}

pub open spec fn ng_of(b: int, bshift: int, cg: int) -> int {
    if glo_of(b + 1, bshift) < cg { glo_of(b + 1, bshift) - glo_of(b, bshift) } else { cg - glo_of(b, bshift) }
}

/// Bucket arithmetic in `u64`.
proof fn lemma_bucket_facts(b: u64, s: u64, top: u64)
    requires s < 32, top < 0x8000_0000, b <= top >> s,
    ensures (b << s) <= top, (((b + 1) as u64) << s) == (b << s) + (1u64 << s), 1 <= (1u64 << s), b < 0x8000_0000,
{
    assert(top >> s <= top) by (bit_vector);
    let b1 = (b + 1) as u64;
    assert((b << s) <= top && (b1 << s) == (b << s) + (1u64 << s) && 1 <= (1u64 << s) && b < 0x8000_0000) by (bit_vector)
        requires s < 32, top < 0x8000_0000, b <= top >> s, b1 == b + 1;
}

proof fn lemma_last_bucket(b: u64, s: u64, top: u64)
    requires s < 32, top < 0x8000_0000, b == top >> s,
    ensures (((b + 1) as u64) << s) > top,
{
    assert(top >> s <= top) by (bit_vector);
    let b1 = (b + 1) as u64;
    assert((b1 << s) > top) by (bit_vector) requires s < 32, top < 0x8000_0000, b == top >> s, b1 == b + 1;
}

proof fn lemma_in_bucket(g: u64, b: u64, s: u64)
    requires s < 32, g < 0x8000_0000, b < 0x8000_0000,
    ensures (g >> s) == b <==> ((b << s) <= g && g < (b << s) + (1u64 << s)),
{
    assert((g >> s) == b <==> ((b << s) <= g && g < (b << s) + (1u64 << s))) by (bit_vector)
        requires s < 32, g < 0x8000_0000, b < 0x8000_0000;
}

proof fn lemma_shift_zero(s: u64)
    requires s < 64,
    ensures (0u64 << s) == 0,
{
    assert((0u64 << s) == 0) by (bit_vector) requires s < 64;
}

/// Bucket arithmetic: bucket `b` holds the ids `glo_of(b) .. glo_of(b) + ng_of(b)`, and the buckets follow each other.
proof fn lemma_bucket_ids(g: int, b: int, bshift: int, cg: int, nbk: int)
    requires 0 <= bshift < 32, 0 <= g < cg <= GID_LIMIT, 0 <= b < nbk, nbk as int == ((cg - 1) as u64 >> bshift as u64) + 1,
    ensures
        bucket(g, bshift) == b <==> glo_of(b, bshift) <= g < glo_of(b, bshift) + ng_of(b, bshift, cg),
        0 <= glo_of(b, bshift) < cg, 1 <= ng_of(b, bshift, cg), glo_of(b, bshift) + ng_of(b, bshift, cg) <= cg,
        ng_of(b, bshift, cg) <= GID_LIMIT,
        b + 1 < nbk ==> glo_of(b, bshift) + ng_of(b, bshift, cg) == glo_of(b + 1, bshift),
        b + 1 == nbk ==> glo_of(b, bshift) + ng_of(b, bshift, cg) == cg,
        0 <= bucket(g, bshift) < nbk,
        b == 0 ==> glo_of(b, bshift) == 0,
{
    let top = (cg - 1) as u64;
    let su = bshift as u64;
    let bu = b as u64;
    let gu = g as u64;
    assert(bu <= top >> su);
    lemma_bucket_facts(bu, su, top);
    lemma_in_bucket(gu, bu, su);
    if b + 1 < nbk {
        lemma_bucket_facts((bu + 1) as u64, su, top);
    } else {
        lemma_last_bucket(bu, su, top);
    }
    lemma_shift_mono(gu, top, su);
    if b == 0 { lemma_shift_zero(su); }
}

/// The entries of bucket `b`: their group ids lie in the bucket, their supplier ids in the bit set.
proof fn lemma_cnt_in(jouts: Seq<Vec<Vec<u64>>>, rs: Seq<(usize, usize)>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>,
    si: SuppIds, eb: Seq<u64>, cg: int, bshift: int, nbk: int, sv: StoresView, ps: Seq<Literal>, b: int)
    requires
        joined(jouts, rs, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps), keys_ok(sv), ids_ok(si, eb, sv),
        1 <= cg <= GID_LIMIT, 0 <= bshift < 32, nbk == ((cg - 1) as u64 >> bshift as u64) + 1, 0 <= b < nbk,
    ensures ({
        let g = gathered(jouts, b, jouts.len() as int);
        &&& forall|w: int| 0 <= w < jouts.len() ==> b < (#[trigger] jouts[w])@.len()
        &&& keys_in(g, glo_of(b, bshift), ng_of(b, bshift, cg))
        &&& forall|i: int| 0 <= i < g.len() ==> #[trigger] in_bits(eb, evalue(g[i]) as int)
    }),
{
    let g = gathered(jouts, b, jouts.len() as int);
    let glo = glo_of(b, bshift);
    lemma_bucket_ids(0, b, bshift, cg, nbk);
    assert forall|w: int| 0 <= w < jouts.len() implies b < (#[trigger] jouts[w])@.len() by {
        assert(join_ok(jouts[w]@, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps, rs[w].0 as int, rs[w].1 as int));
    }
    assert forall|i: int| 0 <= i < g.len() implies 0 <= #[trigger] ekey(g[i], glo) < ng_of(b, bshift, cg)
        && in_bits(eb, evalue(g[i]) as int) by {
        lemma_cnt_entry(jouts, rs, kb, kt, szl, gt, si, eb, cg, bshift, nbk, sv, ps, b, i);
    }
    assert forall|i: int| 0 <= i < g.len() implies #[trigger] in_bits(eb, evalue(g[i]) as int) by {
        lemma_cnt_entry(jouts, rs, kb, kt, szl, gt, si, eb, cg, bshift, nbk, sv, ps, b, i);
    }
    assert(keys_in(g, glo, ng_of(b, bshift, cg)));
}

/// One gathered entry of bucket `b`.
proof fn lemma_cnt_entry(jouts: Seq<Vec<Vec<u64>>>, rs: Seq<(usize, usize)>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>,
    si: SuppIds, eb: Seq<u64>, cg: int, bshift: int, nbk: int, sv: StoresView, ps: Seq<Literal>, b: int, i: int)
    requires
        joined(jouts, rs, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps), keys_ok(sv), ids_ok(si, eb, sv),
        1 <= cg <= GID_LIMIT, 0 <= bshift < 32, nbk == ((cg - 1) as u64 >> bshift as u64) + 1, 0 <= b < nbk,
        0 <= i < gathered(jouts, b, jouts.len() as int).len(),
    ensures ({
        let e = gathered(jouts, b, jouts.len() as int)[i];
        &&& 0 <= ekey(e, glo_of(b, bshift)) < ng_of(b, bshift, cg)
        &&& in_bits(eb, evalue(e) as int)
    }),
{
    hide(jq);
    let g = gathered(jouts, b, jouts.len() as int);
    lemma_gathered_index(jouts, b, jouts.len() as int, i);
    let (w, x) = choose|w: int, x: int| 0 <= w < jouts.len() && 0 <= x < jouts[w]@[b]@.len()
        && g[i] == #[trigger] jouts[w]@[b]@[x];
    assert(join_ok(jouts[w]@, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps, rs[w].0 as int, rs[w].1 as int));
    let e = jouts[w]@[b]@[x];
    assert(entry_valid(e, b, kb, kt, szl, gt, si, cg, bshift, sv, ps, rs[w].0 as int, rs[w].1 as int));
    let c = choose|c: int| rs[w].0 <= c < rs[w].1 && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, ekey(e, 0)) && sid_of(si, ps_skeys(sv)[c], evalue(e) as int);
    lemma_in_bounds(rs, ps_n(sv) as int, w);
    assert(is_supplier(sv, ps_skeys(sv)[c] as int));
    lemma_bucket_ids(ekey(e, 0), b, bshift, cg, nbk);
}

/// The counts per bucket: the present groups `pres` of all buckets in group id order, and the count `cnt[g]` of every
/// group id `g` (ghost); `big` when a count does not fit.
fn run_counts(jouts: &Arc<Vec<Vec<Vec<u64>>>>, eb: &Arc<Vec<u64>>, cg: usize, bshift: u32, nbk: usize, workers: usize, dispatch: &mut Dispatch,
    Ghost(kb): Ghost<Seq<Seq<u8>>>, Ghost(kt): Ghost<Seq<Seq<u8>>>, Ghost(szl): Ghost<Seq<i64>>, Ghost(gt): Ghost<Seq<u64>>, Ghost(si): Ghost<SuppIds>,
    Ghost(rs): Ghost<Seq<(usize, usize)>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: (Vec<u64>, Ghost<Seq<u64>>, bool))
    requires
        joined(jouts@, rs, kb, kt, szl, gt, si, cg as int, bshift as int, nbk as int, sv, ps), keys_ok(sv),
        ids_ok(si, eb@, sv), eb@.len() < 0x100_0000_0000_0000,
        1 <= workers <= MAX_WORKERS, 1 <= cg <= GID_LIMIT, bshift < 32, nbk as int == ((cg - 1) as u64 >> bshift as u64) + 1,
    ensures ({
        let (pres, cnt, big) = (r.0@, r.1@, r.2);
        &&& cnt.len() == cg
        &&& forall|g: int| 0 <= g < cg ==> #[trigger] cnt[g] == fresh(as_ints(kvals(gathered(jouts@, bucket(g, bshift as int),
            jouts@.len() as int), glo_of(bucket(g, bshift as int), bshift as int), g - glo_of(bucket(g, bshift as int), bshift as int))), eb@).len()
        &&& !big ==> pres_part(pres, cnt, 0)
    }),
{
    let ghost (bs, cgi, nbki) = (bshift as int, cg as int, nbk as int);
    // The number of entries; a bucket with more than its share of them is split by supplier id (`count_split`).
    let mut total: usize = 0;
    let mut w: usize = 0;
    while w < jouts.len()
        decreases jouts@.len() - w,
    {
        let mut x: usize = 0;
        while x < jouts[w].len()
            invariant w < jouts@.len(),
            decreases jouts@[w as int]@.len() - x,
        {
            let l = jouts[w][x].len();
            total = if total < usize::MAX - l { total + l } else { usize::MAX };
            x = x + 1;
        }
        w = w + 1;
    }
    // A worker's share of the entries; a bucket of more than four shares is split into about two pieces per share
    // (a split costs two more fork_joins and a pass over the bucket's group-id range on the calling thread).
    let share: usize = if total / workers > 0 { total / workers } else { 1 };
    let npmax: usize = if workers >= 64 { 128 } else { 2 * workers };
    let mut meta: Vec<(u64, usize, bool)> = Vec::new();
    let mut nps: Vec<usize> = Vec::new();
    let mut tasks: Vec<CntTask> = Vec::new();
    let mut b: usize = 0;
    while b < nbk
        invariant
            b <= nbk, tasks@.len() == b, meta@.len() == b, nps@.len() == b, 1 <= npmax <= 128, share >= 1,
            forall|j: int| 0 <= j < b ==> #[trigger] meta@[j] == (tasks@[j].glo, tasks@[j].ng, tasks@[j].skip),
            forall|j: int| 0 <= j < b ==> 1 <= #[trigger] nps@[j] <= 128, 1 <= cg <= GID_LIMIT, bshift < 32, nbk as int == ((cg - 1) as u64 >> bshift as u64) + 1,
            joined(jouts@, rs, kb, kt, szl, gt, si, cg as int, bshift as int, nbk as int, sv, ps), keys_ok(sv),
            ids_ok(si, eb@, sv), eb@.len() < 0x100_0000_0000_0000, bs == bshift, cgi == cg, nbki == nbk,
            forall|j: int| 0 <= j < b ==> (#[trigger] tasks@[j]).b == j && tasks@[j].glo == glo_of(j, bs) && tasks@[j].ng == ng_of(j, bs, cgi)
                && tasks@[j].ins == *jouts && tasks@[j].ebits == *eb && tasks@[j].pre(),
        decreases nbk - b,
    {
        proof { lemma_bucket_ids(0, b as int, bs, cgi, nbki); }
        let glo = (b as u64) << (bshift as u64);
        let gend: u64 = if (((b + 1) as u64) << (bshift as u64)) < cg as u64 { ((b + 1) as u64) << (bshift as u64) } else { cg as u64 };
        proof {
            if b + 1 < nbk {
                assert(gend as int == glo_of(b + 1, bs));
            }
        }
        let ng = (gend - glo) as usize;
        let mut task = CntTask { b, glo, ng, ins: jouts.clone(), ebits: eb.clone(), skip: false };
        proof {
            assert(ng as int == ng_of(b as int, bs, cgi));
            lemma_cnt_in(jouts@, rs, kb, kt, szl, gt, si, eb@, cgi, bs, nbki, sv, ps, b as int);
            lemma_bucket_ids(0, b as int, bs, cgi, nbki);
            assert(task.glo as int == glo_of(b as int, bs));
            assert(task.glo + task.ng <= 0x8000_0000);
            assert(task.ebits@.len() < 0x100_0000_0000_0000);
            assert(task.pre());
        }
        // The bucket's entries.
        proof { assert(cnt_pre(task)); }
        let mut sz: usize = 0;
        let mut w: usize = 0;
        while w < jouts.len()
            invariant
                forall|x: int| 0 <= x < jouts@.len() ==> b < (#[trigger] jouts@[x])@.len(),
            decreases jouts@.len() - w,
        {
            let l = jouts[w][b].len();
            sz = if sz < usize::MAX - l { sz + l } else { usize::MAX };
            w = w + 1;
        }
        if workers > 1 && sz >= 32768 && sz / 4 > share && ng / 4 <= sz / 2 + 0x4_0000 {
            task.skip = true;
        }
        let q = sz / share;
        let np = if q >= 64 { npmax } else if 2 * q + 1 < npmax { 2 * q + 1 } else { npmax };
        meta.push((task.glo, task.ng, task.skip));
        nps.push(np);
        tasks.push(task);
        b = b + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return (Vec::new(), Ghost(Seq::empty()), true); },
    };
    let mut outs = outs;
    let ghost ov = outs@;
    let ghost mut cnt: Seq<u64> = Seq::empty();
    let mut pres: Vec<u64> = Vec::new();
    let mut big = false;
    proof { lemma_bucket_ids(0, 0, bs, cgi, nbki); }
    let mut b: usize = 0;
    while b < nbk
        invariant
            b <= nbk, ov.len() == nbk, tv.len() == nbk, outs@ == ov.skip(b as int), 1 <= cg <= GID_LIMIT, bshift < 32,
            nbk as int == ((cg - 1) as u64 >> bshift as u64) + 1, bs == bshift, cgi == cg, nbki == nbk,
            forall|j: int| 0 <= j < nbk ==> (#[trigger] tv[j]).b == j && tv[j].glo == glo_of(j, bs) && tv[j].ng == ng_of(j, bs, cgi)
                && tv[j].ins == *jouts && tv[j].ebits == *eb && tv[j].post(ov[j]) && tv[j].pre(),
            meta@.len() == nbk, forall|j: int| 0 <= j < nbk ==> #[trigger] meta@[j] == (tv[j].glo, tv[j].ng, tv[j].skip),
            nps@.len() == nbk, forall|j: int| 0 <= j < nbk ==> 1 <= #[trigger] nps@[j] <= 128,
            cnt.len() == if b == nbk { cgi } else { glo_of(b as int, bs) },
            forall|g: int| 0 <= g < cnt.len() ==> #[trigger] cnt[g] == fresh(as_ints(kvals(gathered(jouts@, bucket(g, bs),
                jouts@.len() as int), glo_of(bucket(g, bs), bs), g - glo_of(bucket(g, bs), bs))), eb@).len(),
            !big ==> pres_part(pres@, cnt, 0),
        decreases nbk - b,
    {
        proof {
            lemma_bucket_ids(0, b as int, bs, cgi, nbki);
            assert(tv[b as int].post(ov[b as int]));
        }
        let o = outs.remove(0);
        proof { assert(o == ov[b as int]); assert(ov.skip(b as int).remove(0) =~= ov.skip(b + 1)); }
        let ghost d = o.dense@;
        let ghost cnt0 = cnt;
        let ghost p0 = pres@;
        proof { assert(cnt_post(tv[b as int], ov[b as int])); assert(cnt_pre(tv[b as int])); }
        let (glo, ng, skip) = meta[b];
        let np = nps[b];
        let (q0, qbig) = if skip {
            count_split(jouts, b, glo, ng, eb, np, dispatch)
        } else {
            (o.pres, o.big)
        };
        proof {
            if !qbig {
                let gb = gathered(jouts@, b as int, jouts@.len() as int);
                assert(cnt_pre(tv[b as int]));
                assert forall|k: int| 0 <= k < ng implies #[trigger] d[k] == dense_of(gb, glo as int, ng as int, eb@)[k] by {
                    lemma_fresh_bound_entries(gb, glo as int, k, eb@);
                }
                assert(d =~= dense_of(gb, glo as int, ng as int, eb@));
                assert(pres_part(q0@, d, glo as int));
            }
        }
        if qbig || big {
            big = true;
        } else {
            let mut q = q0;
            proof {
                assert(cnt0.len() == glo_of(b as int, bs));
                lemma_pres_concat(p0, cnt0, q@, d);
            }
            pres.append(&mut q);
        }
        proof {
            cnt = cnt + d;
            assert forall|g: int| 0 <= g < cnt.len() implies #[trigger] cnt[g] == fresh(as_ints(kvals(gathered(jouts@, bucket(g, bs),
                jouts@.len() as int), glo_of(bucket(g, bs), bs), g - glo_of(bucket(g, bs), bs))), eb@).len() by {
                if g < cnt0.len() {
                    assert(cnt[g] == cnt0[g]);
                } else {
                    let k = g - cnt0.len();
                    lemma_bucket_ids(g, b as int, bs, cgi, nbki);
                    assert(bucket(g, bs) == b);
                    assert(cnt[g] == d[k]);
                }
            }
        }
        b = b + 1;
    }
    (pres, Ghost(cnt), big)
}

/// Concatenated present lists of consecutive group id ranges.
proof fn lemma_pres_concat(p: Seq<u64>, c: Seq<u64>, q: Seq<u64>, d: Seq<u64>)
    requires pres_part(p, c, 0), pres_part(q, d, c.len() as int),
    ensures pres_part(p + q, c + d, 0),
{
    lemma_pres_concat_vals(p, c, q, d);
    lemma_pres_concat_order(p, c, q, d);
    lemma_pres_concat_all(p, c, q, d);
}

proof fn lemma_pres_concat_vals(p: Seq<u64>, c: Seq<u64>, q: Seq<u64>, d: Seq<u64>)
    requires pres_part(p, c, 0), pres_part(q, d, c.len() as int),
    ensures forall|i: int| 0 <= i < (p + q).len() ==> ({
        let g = (#[trigger] (p + q)[i] >> 32u64) as int;
        &&& 0 <= g < 0 + (c + d).len()
        &&& 0 < (c + d)[g - 0] < 0xFFFF_FFFF
        &&& ((p + q)[i] & 0xFFFF_FFFFu64) == (c + d)[g - 0]
    }),
{
    let (pq, cd) = (p + q, c + d);
    assert forall|i: int| 0 <= i < pq.len() implies ({
        let g = (#[trigger] pq[i] >> 32u64) as int;
        &&& 0 <= g < 0 + cd.len()
        &&& 0 < cd[g - 0] < 0xFFFF_FFFF
        &&& (pq[i] & 0xFFFF_FFFFu64) == cd[g - 0]
    }) by {
        if i < p.len() { assert(pq[i] == p[i]); } else { assert(pq[i] == q[i - p.len()]); }
    }
}

proof fn lemma_pres_concat_order(p: Seq<u64>, c: Seq<u64>, q: Seq<u64>, d: Seq<u64>)
    requires pres_part(p, c, 0), pres_part(q, d, c.len() as int),
    ensures forall|i: int, j: int| 0 <= i < j < (p + q).len() ==> ((p + q)[i] >> 32u64) < ((p + q)[j] >> 32u64),
{
    let pq = p + q;
    assert forall|i: int, j: int| 0 <= i < j < pq.len() implies (pq[i] >> 32u64) < (pq[j] >> 32u64) by {
        if j < p.len() {
            assert(pq[i] == p[i] && pq[j] == p[j]);
        } else if i < p.len() {
            assert(pq[i] == p[i] && pq[j] == q[j - p.len()]);
        } else {
            assert(pq[i] == q[i - p.len()] && pq[j] == q[j - p.len()]);
        }
    }
}

proof fn lemma_pres_concat_all(p: Seq<u64>, c: Seq<u64>, q: Seq<u64>, d: Seq<u64>)
    requires pres_part(p, c, 0), pres_part(q, d, c.len() as int),
    ensures forall|k: int| 0 <= k < (c + d).len() && #[trigger] (c + d)[k] > 0 ==> exists|i: int| 0 <= i < (p + q).len()
        && ((p + q)[i] >> 32u64) as int == 0 + k,
{
    let (pq, cd) = (p + q, c + d);
    assert forall|k: int| 0 <= k < cd.len() && #[trigger] cd[k] > 0 implies exists|i: int| 0 <= i < pq.len()
        && (pq[i] >> 32u64) as int == 0 + k by {
        if k < c.len() {
            assert(cd[k] == c[k]);
            let i = choose|i: int| 0 <= i < p.len() && (p[i] >> 32u64) as int == 0 + k;
            assert(pq[i] == p[i]);
        } else {
            assert(cd[k] == d[k - c.len()]);
            let i = choose|i: int| 0 <= i < q.len() && (q[i] >> 32u64) as int == c.len() + (k - c.len());
            assert(pq[p.len() + i] == q[i]);
        }
    }
}

// ------------------------------------------------------------------------------------------------ the link

/// The count of group id `g` is the statement's count of the group of its full code, and the group exists iff it is
/// positive.
proof fn lemma_count_link(jouts: Seq<Vec<Vec<u64>>>, rs: Seq<(usize, usize)>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>,
    si: SuppIds, eb: Seq<u64>, nbits: int, cg: int, bshift: int, nbk: int, sv: StoresView, ps: Seq<Literal>, g: int)
    requires
        joined(jouts, rs, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps), fast_ok(sv, ps, kb, kt, szl), sids_all(si, eb, nbits, sv),
        cg == gt.len(), codes_inc(gt), forall|h: int| 0 <= h < gt.len() ==> (#[trigger] gt[h] as int) < kb.len() * kt.len() * szl.len(),
        1 <= cg <= GID_LIMIT, 0 <= bshift < 32, nbk == ((cg - 1) as u64 >> bshift as u64) + 1,
        0 <= g < cg,
    ensures ({
        let b = bucket(g, bshift);
        let n = fresh(as_ints(kvals(gathered(jouts, b, jouts.len() as int), glo_of(b, bshift), g - glo_of(b, bshift))), eb).len();
        &&& n == gcount(sv, ps, grow(kb, kt, szl, gt[g] as int))
        &&& (is_group(sv, ps, grow(kb, kt, szl, gt[g] as int)) <==> n > 0)
    }),
{
    let b = bucket(g, bshift);
    let glo = glo_of(b, bshift);
    let gs = gathered(jouts, b, jouts.len() as int);
    let kv = kvals(gs, glo, g - glo);
    let vs = as_ints(kv);
    let vals = vs.to_set();
    lemma_bucket_ids(g, 0, bshift, cg, nbk);
    lemma_bucket_ids(g, b, bshift, cg, nbk);
    assert forall|d: int| #[trigger] vals.contains(d) <==> exists|c: int| 0 <= c < ps_n(sv)
        && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g) && sid_of(si, ps_skeys(sv)[c], d) by {
        if vals.contains(d) {
            lemma_link_from(jouts, rs, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps, g, d);
        }
        if exists|c: int| 0 <= c < ps_n(sv) && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g) && sid_of(si, ps_skeys(sv)[c], d) {
            let c = choose|c: int| 0 <= c < ps_n(sv) && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g) && sid_of(si, ps_skeys(sv)[c], d);
            assert(is_supplier(sv, ps_skeys(sv)[c] as int));
            lemma_link_to(jouts, rs, kb, kt, szl, gt, si, eb, nbits, cg, bshift, nbk, sv, ps, g, d, c);
        }
    }
    assert(fresh(vs, eb) =~= vals.filter(|d: int| !bit_at(eb, d)));
    lemma_group_count(sv, ps, kb, kt, szl, gt, si, eb, g, vals);
}

/// An id among the counted values of group id `g` is that of a row joining group `g`.
proof fn lemma_link_from(jouts: Seq<Vec<Vec<u64>>>, rs: Seq<(usize, usize)>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>,
    si: SuppIds, cg: int, bshift: int, nbk: int, sv: StoresView, ps: Seq<Literal>, g: int, d: int)
    requires
        joined(jouts, rs, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps),
        1 <= cg <= GID_LIMIT, 0 <= bshift < 32, nbk == ((cg - 1) as u64 >> bshift as u64) + 1, 0 <= g < cg,
        as_ints(kvals(gathered(jouts, bucket(g, bshift), jouts.len() as int), glo_of(bucket(g, bshift), bshift),
            g - glo_of(bucket(g, bshift), bshift))).to_set().contains(d),
    ensures exists|c: int| 0 <= c < ps_n(sv) && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g) && sid_of(si, ps_skeys(sv)[c], d),
{
    let b = bucket(g, bshift);
    let glo = glo_of(b, bshift);
    let gs = gathered(jouts, b, jouts.len() as int);
    let kv = kvals(gs, glo, g - glo);
    let vs = as_ints(kv);
    lemma_bucket_ids(g, 0, bshift, cg, nbk);
    lemma_bucket_ids(g, b, bshift, cg, nbk);
    let x = choose|x: int| 0 <= x < vs.len() && vs[x] == d;
    let v = kv[x];
    assert(kv.contains(v));
    lemma_kvals_iff(gs, glo, g - glo, v);
    let i = choose|i: int| 0 <= i < gs.len() && ekey(gs[i], glo) == g - glo && #[trigger] evalue(gs[i]) == v;
    lemma_gathered_index(jouts, b, jouts.len() as int, i);
    let (w, y) = choose|w: int, y: int| 0 <= w < jouts.len() && 0 <= y < jouts[w]@[b]@.len() && gs[i] == #[trigger] jouts[w]@[b]@[y];
    assert(join_ok(jouts[w]@, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps, rs[w].0 as int, rs[w].1 as int));
    let e = jouts[w]@[b]@[y];
    assert(entry_valid(e, b, kb, kt, szl, gt, si, cg, bshift, sv, ps, rs[w].0 as int, rs[w].1 as int));
    let c = choose|c: int| rs[w].0 <= c < rs[w].1 && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, ekey(e, 0)) && sid_of(si, ps_skeys(sv)[c], evalue(e) as int);
    lemma_in_bounds(rs, ps_n(sv) as int, w);
    assert(ekey(e, 0) == g);
}

/// The id of a row joining group `g` is among the counted values of group id `g`.
proof fn lemma_link_to(jouts: Seq<Vec<Vec<u64>>>, rs: Seq<(usize, usize)>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>,
    si: SuppIds, eb: Seq<u64>, nbits: int, cg: int, bshift: int, nbk: int, sv: StoresView, ps: Seq<Literal>, g: int, d: int, c: int)
    requires
        joined(jouts, rs, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps), sid_fn(si),
        si.offset ==> forall|b: int| 0 <= b < supp_n(sv) ==> 0 <= #[trigger] s_keys(sv)[b] - si.smin < nbits,
        nbits <= 0x1_0000_0000, is_supplier(sv, ps_skeys(sv)[c] as int),
        1 <= cg <= GID_LIMIT, 0 <= bshift < 32, nbk == ((cg - 1) as u64 >> bshift as u64) + 1, 0 <= g < cg,
        0 <= c < ps_n(sv), jq(kb, kt, szl, gt, sv, ps, c, g), sid_of(si, ps_skeys(sv)[c], d),
    ensures
        as_ints(kvals(gathered(jouts, bucket(g, bshift), jouts.len() as int), glo_of(bucket(g, bshift), bshift),
            g - glo_of(bucket(g, bshift), bshift))).to_set().contains(d),
{
    hide(jq);
    let b = bucket(g, bshift);
    let glo = glo_of(b, bshift);
    let gs = gathered(jouts, b, jouts.len() as int);
    let kv = kvals(gs, glo, g - glo);
    let vs = as_ints(kv);
    lemma_bucket_ids(g, 0, bshift, cg, nbk);
    lemma_bucket_ids(g, b, bshift, cg, nbk);
    lemma_covered(rs, ps_n(sv) as int, c);
    let t = choose|t: int| 0 <= t < rs.len() && rs[t].0 <= c < #[trigger] rs[t].1;
    assert(join_ok(jouts[t]@, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps, rs[t].0 as int, rs[t].1 as int));
    assert(row_done(jouts[t]@, si, bshift, sv, c, g));
    let d2 = choose|d2: int| #[trigger] sid_of(si, ps_skeys(sv)[c], d2) && jouts[t]@[b]@.contains(jentry(g, d2));
    assert(d2 == d);
    let bb = choose|bb: int| 0 <= bb < supp_n(sv) && s_keys(sv)[bb] == ps_skeys(sv)[c] as int;
    assert(0 <= d < 0x1_0000_0000) by {
        if si.offset { assert(0 <= s_keys(sv)[bb] - si.smin < nbits); }
    }
    let y = choose|y: int| 0 <= y < jouts[t]@[b]@.len() && jouts[t]@[b]@[y] == jentry(g, d);
    lemma_entry_in_vals(jouts, b, glo, g, d, t, y);
}

/// A listed entry `jentry(g, d)` of bucket `b` puts `d` among the counted values of `g`.
proof fn lemma_entry_in_vals(jouts: Seq<Vec<Vec<u64>>>, b: int, glo: int, g: int, d: int, t: int, y: int)
    requires 0 <= t < jouts.len(), 0 <= y < jouts[t]@[b]@.len(), jouts[t]@[b]@[y] == jentry(g, d),
        0 <= g < 0x1_0000_0000, 0 <= d < 0x1_0000_0000, 0 <= b,
    ensures as_ints(kvals(gathered(jouts, b, jouts.len() as int), glo, g - glo)).to_set().contains(d),
{
    let gs = gathered(jouts, b, jouts.len() as int);
    let kv = kvals(gs, glo, g - glo);
    let vs = as_ints(kv);
    lemma_jentry(g as u64, d as u64);
    lemma_gathered_contains(jouts, b, jouts.len() as int, t, y);
    let i = choose|i: int| 0 <= i < gs.len() && gs[i] == jentry(g, d);
    assert(ekey(gs[i], glo) == g - glo && evalue(gs[i]) == d as u32);
    lemma_kvals_iff(gs, glo, g - glo, d as u32);
    let x = choose|x: int| 0 <= x < kv.len() && kv[x] == d as u32;
    assert(vs[x] == d);
}

// ------------------------------------------------------------------------------------------------ the general path

/// No part type's `LIKE` fails under a pattern without a dangling escape.
pub proof fn lemma_types_ok(sv: StoresView, ps: Seq<Literal>)
    requires like_total(pat_lit(ps)),
    ensures forall|a: int| 0 <= a < part_n(sv) ==> #[trigger] type_res(sv, ps, a) is Ok,
{
    assert forall|a: int| 0 <= a < part_n(sv) implies #[trigger] type_res(sv, ps, a) is Ok by {
        assert(like_res(p_type(sv, a), pat_lit(ps)) is Ok);
    }
}

/// The general path's answer (see the module comment).
pub fn general_answer(c: &Cols, params: &Params, szl: &Vec<i64>, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>) -> (r: FastOut)
    requires
        cols_ok(*c, sv), stores_wf(sv), keys_ok(sv), param_domain(params@), sizes_ok(szl@, params@), ints_inc(szl@),
        1 <= workers <= MAX_WORKERS, c.np >= 1, c.nq >= 1, c.ns >= 1,
        forall|a: int| 0 <= a < part_n(sv) ==> #[trigger] type_res(sv, params@, a) is Ok,
    ensures
        r matches FastOut::Done(cols) ==> columns_wf(cols) && forall|db: Database| #[trigger] bound_db(sv, db)
            ==> ordered_ok(db, query_spec_at(params@), Ok::<Relation, SqlError>(columns_view(cols))),
{
    let ghost ps = params@;
    proof { lemma_params(ps); }
    if c.np as u64 >= 0x1_0000_0000u64 || c.ns >= 0xFFFF_FFF0 {
        return FastOut::Fallback;
    }
    // The excluded suppliers and the range of the part keys.
    let supp = match supp_pass(c, Ghost(sv), workers, dispatch) {
        Ok(s) => s,
        Err(e) => return FastOut::Failed(e),
    };
    let (pmin, pmax) = key_range(c.p_key, workers, dispatch);
    // Dictionaries from a sample, with their flags.
    let (bd, td) = sample_dicts(c.brand, c.ptype, c.np, 4096, workers, dispatch);
    let mut bskip: Vec<bool> = Vec::new();
    let mut tskip: Vec<bool> = Vec::new();
    extend_brand_flags(&bd, params.p0, &mut bskip);
    extend_type_flags(&td, params.p1, &mut tskip);
    if td.count() >= TID_LIMIT {
        return FastOut::Fallback;
    }
    let (smask, sslot) = size_mask(szl);
    let nparts = index_parts(workers, c.np);
    let mut pplan = make_plan(pmin, pmax, c.np, nparts, 0);
    if !pplan.dense {
        // Sparse keys are hashed under a seed from all keys.
        let pseed = key_seed(c.p_key, workers, dispatch);
        pplan = make_plan(pmin, pmax, c.np, nparts, pseed);
    }
    proof {
        assert forall|a: int| 0 <= a < c.np implies 0 <= #[trigger] plan_part(pplan, p_keys(sv)[a]) by {
            assert(pmin <= c.p_key@[a] <= pmax);
        }
    }
    let ctx = Arc::new(make_ctx(c, szl, smask, &sslot, bd, td, &bskip, &tskip, pplan, Ghost(sv), Ghost(ps)));
    // The part pass.
    let ghost (kb0, kt0) = (ctx.bdict.keys(), ctx.tdict.keys());
    let (pouts, splits, nq, Ghost(rs)) = run_part_pass(&ctx, workers, dispatch);
    let mut any_miss = false;
    let mut t: usize = 0;
    while t < pouts.len()
        invariant t <= pouts@.len(), !any_miss ==> forall|j: int| 0 <= j < t ==> (#[trigger] pouts@[j]).misses@.len() == 0,
        decreases pouts@.len() - t,
    {
        if pouts[t].misses.len() > 0 {
            any_miss = true;
        }
        t = t + 1;
    }
    // The rows the dictionaries missed; the keys as lists.
    let mut srcs: Vec<Regions> = Vec::new();
    let bkl: KeyList;
    let tkl: KeyList;
    let ghost mut kb: Seq<Seq<u8>> = Seq::empty();
    let ghost mut kt: Seq<Seq<u8>> = Seq::empty();
    if any_miss {
        proof {
            assert forall|t: int, i: int| 0 <= t < pouts@.len() && 0 <= i < pouts@[t].misses@.len()
                implies (#[trigger] pouts@[t].misses@[i]) < c.np by {
                lemma_in_bounds(rs, c.np as int, t);
                assert(misses_ok(pouts@[t].misses@, rs[t].0 as int, rs[t].1 as int, kb0, kt0, sv, ps));
            }
        }
        let (bd2, td2, bs2, ts2) = match complete_misses(&ctx, splits, nq, workers, dispatch, params.p0, params.p1) {
            Some(x) => x,
            None => { return FastOut::Fallback; },
        };
        let ctx2 = Arc::new(make_ctx2(&*ctx, bd2, td2, bs2, ts2));
        match classify_par(&ctx2, &pouts, dispatch) {
            Some(ex) => { srcs = ex; },
            None => { return FastOut::Fallback; },
        }
        bkl = match key_list(&ctx2.bdict) { Some(x) => x, None => { return FastOut::Fallback; } };
        tkl = match key_list(&ctx2.tdict) { Some(x) => x, None => { return FastOut::Fallback; } };
        proof {
            kb = ctx2.bdict.keys();
            kt = ctx2.tdict.keys();
            lemma_dict_distinct(&ctx2.bdict);
            lemma_dict_distinct(&ctx2.tdict);
        }
    } else {
        bkl = match key_list(&ctx.bdict) { Some(x) => x, None => { return FastOut::Fallback; } };
        tkl = match key_list(&ctx.tdict) { Some(x) => x, None => { return FastOut::Fallback; } };
        proof {
            kb = kb0;
            kt = kt0;
            lemma_dict_distinct(&ctx.bdict);
            lemma_dict_distinct(&ctx.tdict);
            assert(kb0.take(kb0.len() as int) =~= kb0);
            assert(kt0.take(kt0.len() as int) =~= kt0);
        }
    }
    let ghost extra = srcs@;
    let ghost ov = pouts@;
    let mut pouts = pouts;
    let np_ = pouts.len();
    let mut t: usize = 0;
    while t < np_
        invariant
            t <= np_, np_ == ov.len(), pouts@ == ov.skip(t as int), srcs@.len() == extra.len() + t,
            forall|j: int| 0 <= j < extra.len() ==> srcs@[j] == extra[j],
            forall|j: int| 0 <= j < t ==> #[trigger] srcs@[extra.len() + j] == ov[j].reg,
        decreases np_ - t,
    {
        let o = pouts.remove(0);
        proof { assert(o == ov[t as int]); assert(ov.skip(t as int).remove(0) =~= ov.skip(t + 1)); }
        srcs.push(o.reg);
        t = t + 1;
    }
    proof {
        lemma_srcs(ov, rs, extra, srcs@, kb0, kt0, kb, kt, szl@, pplan, sv, ps);
    }
    let nb = bkl.count();
    let nt = tkl.count();
    let ns = szl.len();
    if nb == 0 || nt == 0 || nb as u64 >= 0x1_0000_0000u64 || nt >= TID_LIMIT {
        return FastOut::Fallback;
    }
    proof {
        assert((nb as int) * (nt as int) <= 0xFFFF_FFFF * 0x1FFF_FFFF) by (nonlinear_arith)
            requires nb < 0x1_0000_0000, nt < 0x2000_0000;
        assert((nb as int) * (nt as int) * (ns as int) <= 0xFFFF_FFFF * 0x1FFF_FFFF * 8) by (nonlinear_arith)
            requires (nb as int) * (nt as int) <= 0xFFFF_FFFF * 0x1FFF_FFFF, ns <= 8;
        assert((nb as int) * (nt as int) * (ns as int) >= 1) by (nonlinear_arith) requires nb >= 1, nt >= 1, ns >= 1;
    }
    let p = nb as u64 * nt as u64 * ns as u64;
    let dense = p <= GID_LIMIT as u64;
    // The keys in text order: group ids follow the output order.
    proof {
        assert forall|i: int| 0 <= i < kb.len() implies bkl.koff@[i] <= #[trigger] bkl.koff@[i + 1] <= bkl.kbytes@.len()
            && bkl.kbytes@.subrange(bkl.koff@[i] as int, bkl.koff@[i + 1] as int) == kb[i] by {
            assert(bkl.koff@[i + 1] <= bkl.koff@[kb.len() as int]);
            assert(bkl.keys()[i] == bkl.key(i));
        }
        assert forall|i: int| 0 <= i < kt.len() implies tkl.koff@[i] <= #[trigger] tkl.koff@[i + 1] <= tkl.kbytes@.len()
            && tkl.kbytes@.subrange(tkl.koff@[i] as int, tkl.koff@[i + 1] as int) == kt[i] by {
            assert(tkl.koff@[i + 1] <= tkl.koff@[kt.len() as int]);
            assert(tkl.keys()[i] == tkl.key(i));
        }
    }
    let (bord, rb) = text_order(&bkl.kbytes, &bkl.koff, Ghost(kb), workers, dispatch);
    let (tord, rt) = text_order(&tkl.kbytes, &tkl.koff, Ghost(kt), workers, dispatch);
    let ghost (kbs, kts) = (in_order(kb, bord@), in_order(kt, tord@));
    proof {
        lemma_in_order(kb, bord@, rb@);
        lemma_in_order(kt, tord@, rt@);
        assert forall|a: int| 0 <= a < part_n(sv) implies !#[trigger] missed(kbs, kts, sv, ps, a) by {
            assert(!missed(kb, kt, sv, ps, a));
            assert(kbs.contains(p_brand(sv, a)) == kb.contains(p_brand(sv, a)));
            assert(kts.contains(p_type(sv, a)) == kt.contains(p_type(sv, a)));
        }
        assert(fast_ok(sv, ps, kbs, kts, szl@));
        assert forall|r: int| 0 <= r < kbs.len() implies (#[trigger] bord@[r]) < bkl.n() && bkl.key(bord@[r] as int) == kbs[r] by {
            assert(bkl.keys()[bord@[r] as int] == bkl.key(bord@[r] as int));
        }
        assert forall|r: int| 0 <= r < kts.len() implies (#[trigger] tord@[r]) < tkl.n() && tkl.key(tord@[r] as int) == kts[r] by {
            assert(tkl.keys()[tord@[r] as int] == tkl.key(tord@[r] as int));
        }
        assert(views_ok(bkl, tkl, bord@, tord@, kbs, kts));
    }
    let rb = Arc::new(rb);
    let rt = Arc::new(rt);
    let (s2, tab) = match group_ids(srcs, &rb, &rt, nt, ns, p, dense, dispatch, Ghost(kb), Ghost(kt), Ghost(kbs), Ghost(kts),
        Ghost(szl@), Ghost(pplan), Ghost(sv), Ghost(ps)) {
        Some(x) => x,
        None => { return FastOut::Fallback; },
    };
    answer_from_sources(c, params, szl, bkl, tkl, bord, tord, s2, tab, dense, p, pplan, &supp, workers, dispatch, Ghost(kbs),
        Ghost(kts), Ghost(sv))
}

/// The rest of the general path, from the sources (key, group id): the part index, the supplier ids, the join, the
/// counts and the output.
fn answer_from_sources(c: &Cols, params: &Params, szl: &Vec<i64>, bd: KeyList, td: KeyList, bord: Vec<usize>,
    tord: Vec<usize>, srcs: Vec<Regions>, tab: Arc<Vec<u64>>, dense: bool, p: u64, pplan: Plan, supp: &SuppResult,
    workers: usize, dispatch: &mut Dispatch, Ghost(kb): Ghost<Seq<Seq<u8>>>, Ghost(kt): Ghost<Seq<Seq<u8>>>,
    Ghost(sv): Ghost<StoresView>) -> (r: FastOut)
    requires
        cols_ok(*c, sv), stores_wf(sv), keys_ok(sv), param_domain(params@), sizes_ok(szl@, params@), ints_inc(szl@),
        1 <= workers <= MAX_WORKERS, c.np >= 1, c.nq >= 1, c.ns >= 1, c.ns < 0xFFFF_FFF0,
        forall|a: int| 0 <= a < part_n(sv) ==> #[trigger] type_res(sv, params@, a) is Ok, supp_result_ok(*supp, sv),
        bd.wf(), td.wf(), plan_wf(pplan),
        forall|a: int| 0 <= a < part_n(sv) ==> 0 <= #[trigger] plan_part(pplan, p_keys(sv)[a]),
        gids_ok(srcs@, tab@, dense, kb, kt, szl@, p as int, pplan, sv, params@),
        fast_ok(sv, params@, kb, kt, szl@), texts_inc(kb), texts_inc(kt), views_ok(bd, td, bord@, tord@, kb, kt),
        1 <= kb.len() < 0x1_0000_0000, 1 <= kt.len() < 0x2000_0000, p == kb.len() * kt.len() * szl@.len(),
    ensures
        r matches FastOut::Done(cols) ==> columns_wf(cols) && forall|db: Database| #[trigger] bound_db(sv, db)
            ==> ordered_ok(db, query_spec_at(params@), Ok::<Relation, SqlError>(columns_view(cols))),
{
    let ghost ps = params@;
    let ghost gt = gt_of(tab@, dense, p as int);
    proof { lemma_params(ps); }
    let cg: usize = if dense { p as usize } else { tab.len() };
    proof {
        assert(cg == gt.len());
        assert(codes_inc(gt) && 1 <= gt.len() <= GID_LIMIT);
        assert forall|h: int| 0 <= h < gt.len() implies (#[trigger] gt[h] as int) < kb.len() * kt.len() * szl@.len() by {
            assert((gt[h] as int) < p as int);
        }
    }
    let srcs = Arc::new(srcs);
    // The part index.
    let pidx = match build_part_index(&srcs, pplan, cg, dispatch, Ghost(kb), Ghost(kt), Ghost(szl@), Ghost(gt), Ghost(sv), Ghost(ps)) {
        Some(x) => x,
        None => { return FastOut::Fallback; },
    };
    // Supplier ids and the excluded ids.
    let (sids, eb, Ghost(nbits)) = match build_sids(c, supp, workers, dispatch, Ghost(sv)) {
        Some(x) => x,
        None => { return FastOut::Fallback; },
    };
    // The join and the counts.
    // Two buckets per worker (64 at most), and at least one per 2^24 group ids, so that a bucket's local-id map
    // (`relabel`) never outgrows its table.
    let wb: usize = if workers > 32 { 64 } else { 2 * workers };
    let gb: usize = cg / 0x100_0000 + 1;
    let (bshift, nbk) = bucket_params(cg, if gb > wb { gb } else { wb });
    proof { lemma_covers(pidx, kb, kt, szl@, gt, cg as int, sv, ps); }
    let pidx = Arc::new(pidx);
    let ghost si = sids;
    let sids = Arc::new(sids);
    let (jouts, Ghost(jrs)) = run_join(c, &pidx, &sids, cg, bshift, nbk, workers, dispatch, Ghost(nbits), Ghost(kb), Ghost(kt),
        Ghost(szl@), Ghost(gt), Ghost(sv), Ghost(ps));
    let jouts = Arc::new(jouts);
    let ghost ebv = eb@;
    let eb = Arc::new(eb);
    let (pres, Ghost(cnt), big) = run_counts(&jouts, &eb, cg, bshift, nbk, workers, dispatch, Ghost(kb), Ghost(kt), Ghost(szl@),
        Ghost(gt), Ghost(si), Ghost(jrs), Ghost(sv), Ghost(ps));
    if big {
        return FastOut::Fallback;
    }
    let bl = bd.kbytes.len();
    let tl = td.kbytes.len();
    if bl > usize::MAX / cg || tl > usize::MAX / cg {
        return FastOut::Fallback;
    }
    proof {
        assert(cg * bl <= usize::MAX) by (nonlinear_arith) requires bl <= usize::MAX / cg, cg >= 1;
        assert(cg * tl <= usize::MAX) by (nonlinear_arith) requires tl <= usize::MAX / cg, cg >= 1;
        assert forall|g: int| 0 <= g < cnt.len() implies #[trigger] cnt[g] == gcount(sv, ps, grow(kb, kt, szl@, gt[g] as int))
            && (is_group(sv, ps, grow(kb, kt, szl@, gt[g] as int)) <==> cnt[g] > 0) by {
            lemma_count_link(jouts@, jrs, kb, kt, szl@, gt, si, ebv, nbits, cg as int, bshift as int, nbk as int, sv, ps, g);
        }
        assert forall|g: int| 0 <= g < cnt.len() implies #[trigger] cnt[g] < 0xFFFF_FFFF by {
            if cnt[g] > 0 {
                let i = choose|i: int| 0 <= i < pres@.len() && (pres@[i] >> 32u64) as int == 0 + g;
            }
        }
        assert(tables_ok(kb, kt, szl@, gt, cnt));
        assert(gt_tab(gt, tab@, dense));
    }
    let bda = Arc::new(bd);
    let tda = Arc::new(td);
    let borda = Arc::new(bord);
    let torda = Arc::new(tord);
    let cols = build_output(&bda, &tda, &borda, &torda, szl, &tab, dense, pres, Ghost(kb), Ghost(kt), Ghost(gt), Ghost(cnt),
        workers, dispatch);
    proof {
        lemma_fast_rows(sv, ps, kb, kt, szl@, gt, cnt, columns_view(cols));
        lemma_answer_rows(sv, ps, columns_view(cols));
    }
    FastOut::Done(cols)
}

} // verus!
