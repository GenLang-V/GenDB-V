//! The driver of `partitioned_hash_group_by`: pass 1 on one chunk task per worker, pass 2 in rounds of one task per partition (each
//! worker's buffers reused), the partitions' groups appended into one output, and the link to SQLSpec. Without a
//! distinct argument the few-groups path (`few_groups_aggregation::hg_few`, chunk tables merged by partition) is tried first.
//!
//! Meaning (`asm_ok`): the groups appended so far are over the order `pi` of the tuples (the partitions' scan orders
//! one after the other); group `o` is the run `gst[o] .. gst[o + 1]` of `pi` with representative `pos[o]`, every
//! member with its key row, two groups with different key rows (within a partition by its scan, across partitions
//! because equal key rows hash equally, hence share their partition), and every aggregate value that of the run's
//! values. Once every partition is appended, `pi` is a permutation of the list, so the rows in the order `pi` stand
//! for the same bag (`dense_group_by::lemma_prows`), the members of a group's key are exactly its run (`lemma_members_run`), and
//! `dense_group_by::lemma_group_link` gives the canonical GROUP BY.
//!
//! The key columns are not read on the calling thread: each pass-2 task writes two words per key of every group's
//! representative (`sorted_partition_pass::kw_ok`: the stored integer or the text's byte range), decoded here without touching the
//! column (`stored_key_hashing::kdec`, `asm_kc`); the key and aggregate columns then move into the output relation.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::relation::*;
use crate::spec::equality::*;
use crate::exec::ast::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::expressions::block_evaluation::padded;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::compiled_expressions::{NExpr, nx_spec};
use crate::agent::aggregation::dense::dense_group_by::{
    GOut, gtop_ok, gtop_rows, raw_final, cellv, agg_shape, agg_bound, src_ok, lemma_key_cell, lemma_cellv_order_free,
    lemma_group_link, lemma_prows, perm_n, prows, tcol_tag, lemma_tcol_tag, lemma_rows_nd
};
use crate::agent::aggregation::general_group_by::{
    lemma_rows_tagged_exact, keys_of, gargs_of, rows_tagged, vals_tagged, lemma_members_step, lemma_tagged_exact,
    lemma_dvals_count, lemma_env_row_src
};
use crate::agent::aggregation::count_distinct::count_distinct_by_sorting::{vals_set, lemma_dvals_len};
use crate::agent::aggregation::hash::stored_key_hashing::*;
use crate::agent::aggregation::hash::partitioned_hash_group_by::{
    HPlan, key_env, hplan_wf, plan_env, tgood, dis_env, hpart, dis_shape, txi, HChunk, HCH, HTask1, chunk_ok, HMIN,
    hg_plan, HPART
};
use crate::agent::aggregation::hash::sorted_partition_pass::{
    aval, gvals, HBuf, grp_ok, lemma_gvals_dis, dvals, outs_ok, HPart, kw_ok, kslot, part_ok, hbuf_ok, hbuf_new, HTask2
};
use crate::agent::aggregation::hash::hash_table_partition_pass::{HTask3, hbuf3_ok, hbuf3_new};
use crate::agent::aggregation::hash::hash_group_top_k::{HTop, htop_ok, htop_rows, htop_row};
use crate::engine_link::order_free::*;
use crate::engine_link::congruence::{group_key, group_args};
use crate::bridge::collect::lemma_collect_all;
use crate::agent::support::zeroed_buffers::{zv_i64, zv_u32, zv_u64};
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok};
use crate::agent::values::sql_values::has_tag;

verus! {

// =========================================================================================== the rows' semantics

pub open spec fn targs(pl: HPlan, t: Seq<u32>) -> Row {
    Seq::new(pl.na as nat, |j: int| aval(pl, j, t))
}

proof fn lemma_xcell(c: TCol, i: int)
    requires xcol_ok(c),
    ensures tcol_value(c, i) == xval(c, xint(c, i)),
{
    match c {
        TCol::Date(v) => {
            assert(crate::gendb_entry::source_check::date32_val(v@[i]) == Val::Date(v@[i] as int - 10957));
        },
        _ => {},
    }
}

proof fn lemma_key_val<'a, 'b>(db: Database, env: &Env<'a, 'b>, e: Expr, hk: HKey, tup: Seq<u32>)
    requires
        env_ok(env, db),
        key_env(db, env, e, hk),
        tuple_ok(db, env.inputs@, tup),
        hk.k < tup.len(),
        (tup[hk.k as int] as int) < hk.len,
    ensures eval_expr(db, env_row(db, env, tup), e) == Ok::<Val, SqlError>(hval(hk, tup)),
{
    let s = choose|s: (usize, usize, usize, usize)| #[trigger] src_ok(db, env, e, s) && s.1 == hk.k
        && hk.col == env.tabs.cols@[s.3 as int][s.2 as int] && hk.len == env.tabs.rows@[s.3 as int];
    lemma_key_cell(db, env, s.0 as int, s.1, s.2, s.3, tup);
}

#[verifier::spinoff_prover]
proof fn lemma_row_sem<'a, 'b>(db: Database, env: &Env<'a, 'b>, pl: HPlan, kv: Seq<Expr>, av: Seq<Agg>, tup: Seq<u32>)
    requires
        env_ok(env, db),
        hplan_wf(pl),
        plan_env(db, env, pl, kv, av),
        tuple_ok(db, env.inputs@, tup),
        tgood(pl, tup),
    ensures
        group_input(db, env_row(db, env, tup), kv, av) == Ok::<(Row, Row), SqlError>((hkrow(pl.keys@, tup), targs(pl, tup))),
{
    hide(eval_expr);
    hide(agg_arg);
    reveal(tgood);
    let row = env_row(db, env, tup);
    let kr = hkrow(pl.keys@, tup);
    let ar = targs(pl, tup);
    let er = expr_results(db, row, kv);
    lemma_expr_results_index(db, row, kv);
    assert forall|p: int| 0 <= p < er.len() implies #[trigger] er[p] == Ok::<Val, SqlError>(kr[p]) by {
        assert(key_env(db, env, kv[p], pl.keys@[p]));
        lemma_key_val(db, env, kv[p], pl.keys@[p], tup);
    }
    lemma_collect_all(er, kr);
    assert(full_tuple(db, env.inputs@, tup)) by {
        assert forall|k: int| 0 <= k < env.inputs@.len() implies #[trigger] tup[k] < input_len(db, &env.inputs@[k]) by {
            assert(pl.lens@[k] == input_len(db, &env.inputs@[k]));
        }
    }
    let gr = agg_arg_results(db, row, av);
    lemma_agg_arg_results_index(db, row, av);
    assert forall|j: int| 0 <= j < gr.len() implies #[trigger] gr[j] == Ok::<Val, SqlError>(ar[j]) by {
        if pl.ops@[j] == 5 {
            assert(dis_env(db, env, av[j], pl));
            match av[j] {
                Agg::DistinctAgg(inner) => match *inner {
                    Agg::Count(e) => {
                        let hx = HKey { k: pl.xk, col: pl.xcol, len: pl.xlen };
                        lemma_key_val(db, env, e, hx, tup);
                        lemma_xcell(pl.xcol, tup[pl.xk as int] as int);
                        reveal(agg_arg);
                        reveal(eval_expr);
                    },
                    _ => {},
                },
                _ => {},
            }
        } else {
            assert(agg_bound(db, env, av[j], pl.exprs@[j], pl.tys@[j], pl.ops@[j], false));
            if pl.ops@[j] == 0 {
                assert(pl.exprs@[j] == NExpr::Const(0));
                assert(nx_spec(pl.exprs@[j], tup) == Some(0int));
            } else {
                let e = pl.eix@[j] as int;
                assert(pl.ev@[e] == j);
                assert(nx_spec(pl.exprs@[pl.ev@[e] as int], tup) is Some);
            }
        }
    }
    lemma_collect_all(gr, ar);
    reveal(group_input);
}

pub open spec fn clamp(r: int, a: int, b: int) -> int {
    if r < a { a } else if r < b { r } else { b }
}

proof fn lemma_members_run(ks: Seq<Row>, args: Seq<Row>, k: Row, a: int, b: int, r: int)
    requires
        ks.len() == args.len(),
        0 <= a <= b <= ks.len(),
        0 <= r <= ks.len(),
        forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], k) == (a <= q < b),
    ensures
        group_members(ks.take(r), args.take(r), k) == args.subrange(a, clamp(r, a, b)),
    decreases r,
{
    if r == 0 {
        assert(ks.take(0) =~= Seq::<Row>::empty());
        assert(args.subrange(a, a) =~= Seq::<Row>::empty());
    } else {
        lemma_members_run(ks, args, k, a, b, r - 1);
        lemma_members_step(ks, args, r - 1, k);
        if a <= r - 1 < b {
            assert(args.subrange(a, clamp(r - 1, a, b)).push(args[r - 1]) =~= args.subrange(a, clamp(r, a, b)));
        }
    }
}

// =========================================================================================== the assembly

pub open spec fn gval_ok(pl: HPlan, iv: Seq<Vec<u32>>, pi: Seq<int>, a: int, b: int, j: int, v: SVal<'static>) -> bool {
    &&& agg_value(pl.av@[j], gvals(pl, iv, pi, j, a, b)) == Ok::<Val, SqlError>(v@)
    &&& sval_ok(v)
    &&& agg_order_free(pl.av@[j], gvals(pl, iv, pi, j, a, b))
}

/// The groups appended: over the order `pi` of `P` tuples, `G` groups (see the module comment); `done(p)` holds of
/// the partitions appended.
pub open spec fn asm_ok(pl: HPlan, iv: Seq<Vec<u32>>, n: int, sh: u32, pi: Seq<int>, gst: Seq<int>, gp: Seq<int>,
    pos: Seq<usize>, acols: Seq<Vec<SVal<'static>>>, done: spec_fn(int) -> bool) -> bool {
    &&& asm_pi(pl, iv, n, sh, pi, done)
    &&& asm_gst(gst, pos.len() as int, pi.len() as int)
    &&& gp.len() == pos.len()
    &&& asm_keys(pl, iv, sh, pi, gst, gp, pos, done)
    &&& asm_vals(pl, iv, pi, gst, acols, pos.len() as int)
}

#[verifier::opaque]
pub open spec fn asm_pi(pl: HPlan, iv: Seq<Vec<u32>>, n: int, sh: u32, pi: Seq<int>, done: spec_fn(int) -> bool) -> bool {
    &&& forall|y: int| 0 <= y < pi.len() ==> 0 <= #[trigger] pi[y] < n && tgood(pl, ids_tuple(iv, pi[y]))
            && done(hpart(hhash(pl.keys@, ids_tuple(iv, pi[y])), sh))
    &&& forall|y1: int, y2: int| 0 <= y1 < pi.len() && 0 <= y2 < pi.len() && y1 != y2 ==> #[trigger] pi[y1] != #[trigger] pi[y2]
}

#[verifier::opaque]
pub open spec fn asm_gst(gst: Seq<int>, G: int, P: int) -> bool {
    &&& gst.len() == G + 1
    &&& gst[0] == 0
    &&& gst[G] == P
    &&& forall|o: int| 0 <= o < G ==> #[trigger] gst[o] < gst[o + 1]
}

#[verifier::opaque]
pub open spec fn asm_keys(pl: HPlan, iv: Seq<Vec<u32>>, sh: u32, pi: Seq<int>, gst: Seq<int>, gp: Seq<int>, pos: Seq<usize>,
    done: spec_fn(int) -> bool) -> bool {
    let G = pos.len() as int;
    &&& forall|o: int| 0 <= o < G ==> (#[trigger] pos[o]) as int == pi[gst[o]]
    &&& forall|o: int| 0 <= o < G ==> done(#[trigger] gp[o]) && hpart(hhash(pl.keys@, ids_tuple(iv, pos[o] as int)), sh) == gp[o]
    &&& forall|o: int, y: int| 0 <= o < G && gst[o] <= y < gst[o + 1] ==>
            #[trigger] hkrow(pl.keys@, ids_tuple(iv, pi[y])) == hkrow(pl.keys@, ids_tuple(iv, #[trigger] pos[o] as int))
    &&& forall|o1: int, o2: int| 0 <= o1 < G && 0 <= o2 < G && o1 != o2 ==>
            hkrow(pl.keys@, ids_tuple(iv, #[trigger] pos[o1] as int)) != hkrow(pl.keys@, ids_tuple(iv, #[trigger] pos[o2] as int))
}

#[verifier::opaque]
pub open spec fn asm_vals(pl: HPlan, iv: Seq<Vec<u32>>, pi: Seq<int>, gst: Seq<int>, acols: Seq<Vec<SVal<'static>>>, G: int) -> bool {
    &&& acols.len() == pl.na
    &&& forall|j: int| 0 <= j < pl.na ==> (#[trigger] acols[j])@.len() == G
    &&& forall|j: int, o: int| 0 <= j < pl.na && 0 <= o < G ==> #[trigger] gval_ok(pl, iv, pi, gst[o], gst[o + 1], j, acols[j]@[o])
}

proof fn lemma_gvals_shift(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, pi2: Seq<int>, j: int, a: int, b: int, d: int)
    requires a <= b, forall|y: int| a <= y < b ==> #[trigger] pi2[d + y] == src[y],
    ensures gvals(pl, iv, src, j, a, b) == gvals(pl, iv, pi2, j, d + a, d + b),
{
    assert forall|r: int| 0 <= r < b - a implies #[trigger] gvals(pl, iv, src, j, a, b)[r] == gvals(pl, iv, pi2, j, d + a, d + b)[r] by {
        assert(pi2[d + (a + r)] == src[a + r]);
        assert(d + a + r == d + (a + r));
    }
    assert(gvals(pl, iv, src, j, a, b) =~= gvals(pl, iv, pi2, j, d + a, d + b));
}

proof fn lemma_dis_value(a: Agg, vs: Seq<Val>, dn: i64, t: (u8, u32))
    requires
        dis_shape(a),
        vals_tagged(vs, t),
        forall|i: int| 0 <= i < vs.len() ==> !(#[trigger] vs[i] is Null),
        vals_set(vs).len() == dn,
    ensures
        agg_value(a, vs) == Ok::<Val, SqlError>(Val::Int(dn as int)),
        agg_order_free(a, vs),
{
    lemma_dvals_len(vs, t);
    lemma_dvals_count(vs);
    lemma_tagged_exact(vs, t);
    match a {
        Agg::DistinctAgg(inner) => {
            assert(*inner is Count);
            assert(agg_value(a, vs) == agg_value(*inner, distinct_vals(vs)));
            assert(agg_order_free(*inner, vs));
            assert(vals_exact(vs));
            assert(crate::spec::int::int_in_range(crate::spec::int::IntKind::Int8, dn as int));
        },
        _ => {},
    }
}

/// Aggregate `j`'s value of group `g` of a partition (`None`: a value outside the representation).
#[verifier::spinoff_prover]
fn grp_val(pl: &HPlan, aggs: &Vec<EAgg>, buf: &HBuf, g: usize, j: usize, Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(src): Ghost<Seq<int>>,
    Ghost(a): Ghost<int>, Ghost(b): Ghost<int>) -> (r: Option<SVal<'static>>)
    requires
        hplan_wf(*pl),
        pl.av@ == view_aggs(aggs@),
        j < pl.na,
        g < buf.gc@.len(), g < buf.gd@.len(), g * pl.na + pl.na <= buf.ga@.len(),
        grp_ok(*pl, iv, src, a, b, buf.rq@[g as int] as int, buf.gc@[g as int] as int, buf.ga@, g * pl.na, buf.gd@[g as int] as int),
    ensures
        r matches Some(v) ==> gval_ok(*pl, iv, src, a, b, j as int, v),
{
    proof {
        reveal(grp_ok);
        crate::exec::ast::lemma_view_aggs_index(aggs@);
        assert(view_agg(aggs@[j as int]) == pl.av@[j as int]);
    }
    let na = pl.na;
    let op = pl.ops[j];
    let ghost vs = gvals(*pl, iv, src, j as int, a, b);
    if op == 5 {
        proof {
            lemma_gvals_dis(*pl, iv, src, j as int, a, b);
            assert(dis_shape(pl.av@[j as int]));
            let d = dvals(*pl, iv, src, a, b);
            assert forall|i: int| 0 <= i < d.len() implies has_tag(#[trigger] d[i], tcol_tag(pl.xcol)) && !(d[i] is Null) by {
                lemma_xval(pl.xcol, txi(*pl, ids_tuple(iv, src[a + i])), 0);
            }
            assert(vals_set(d).len() == buf.gd@[g as int]);
            lemma_dis_value(pl.av@[j as int], d, buf.gd@[g as int], tcol_tag(pl.xcol));
        }
        Some(SVal::Int(buf.gd[g]))
    } else {
        let cn = buf.gc[g];
        let _gl = buf.ga.len();
        proof {
            assert(agg_shape(pl.av@[j as int], pl.tys@[j as int], op));
            assert(cellv(pl.av@[j as int], pl.tys@[j as int], cn as int, cn as int, buf.ga@[g * pl.na + j] as int, vs));
            lemma_cellv_order_free(pl.av@[j as int], pl.tys@[j as int], op, cn as int, cn as int, buf.ga@[g * pl.na + j] as int, vs);
        }
        raw_final(&aggs[j], pl.tys[j], op, cn, buf.ga[g * na + j], Ghost(cn as int), Ghost(vs))
    }
}

/// The key columns of the groups appended: key `kp` of group `o` the value on its representative.
#[verifier::opaque]
pub open spec fn asm_kc(pl: HPlan, iv: Seq<Vec<u32>>, pos: Seq<usize>, kc: Seq<Vec<SVal<'static>>>) -> bool {
    &&& kc.len() == pl.keys@.len()
    &&& forall|kp: int| 0 <= kp < kc.len() ==> (#[trigger] kc[kp])@.len() == pos.len()
    &&& forall|kp: int, o: int| 0 <= kp < kc.len() && 0 <= o < pos.len() ==> sval_ok(#[trigger] kc[kp]@[o])
            && kc[kp]@[o]@ == hval(pl.keys@[kp], ids_tuple(iv, pos[o] as int))
}

proof fn lemma_kc_add(pl: HPlan, iv: Seq<Vec<u32>>, pos: Seq<usize>, kc: Seq<Vec<SVal<'static>>>, pos2: Seq<usize>,
    kc2: Seq<Vec<SVal<'static>>>, r: usize, kvs: Seq<SVal<'static>>)
    requires
        asm_kc(pl, iv, pos, kc),
        pos2 == pos.push(r),
        kc2.len() == kc.len(),
        kvs.len() == kc.len(),
        forall|kp: int| 0 <= kp < kc.len() ==> (#[trigger] kc2[kp])@ == kc[kp]@.push(kvs[kp]),
        forall|kp: int| 0 <= kp < kc.len() ==> sval_ok(#[trigger] kvs[kp]) && kvs[kp]@ == hval(pl.keys@[kp], ids_tuple(iv, r as int)),
    ensures asm_kc(pl, iv, pos2, kc2),
{
    reveal(asm_kc);
    assert forall|kp: int, o: int| 0 <= kp < kc2.len() && 0 <= o < pos2.len() implies sval_ok(#[trigger] kc2[kp]@[o])
        && kc2[kp]@[o]@ == hval(pl.keys@[kp], ids_tuple(iv, pos2[o] as int)) by {
        if o < pos.len() {
            assert(kc2[kp]@[o] == kc[kp]@[o]);
            assert(pos2[o] == pos[o]);
        } else {
            assert(kc2[kp]@[o] == kvs[kp]);
        }
    }
}

proof fn lemma_asm_mono(pl: HPlan, iv: Seq<Vec<u32>>, n: int, sh: u32, pi: Seq<int>, gst: Seq<int>, gp: Seq<int>,
    pos: Seq<usize>, acols: Seq<Vec<SVal<'static>>>, d1: spec_fn(int) -> bool, d2: spec_fn(int) -> bool)
    requires asm_ok(pl, iv, n, sh, pi, gst, gp, pos, acols, d1), forall|x: int| #[trigger] d1(x) ==> d2(x),
    ensures asm_ok(pl, iv, n, sh, pi, gst, gp, pos, acols, d2),
{
    reveal(asm_pi);
    reveal(asm_keys);
}

#[verifier::spinoff_prover]
proof fn lemma_asm_add(pl: HPlan, iv: Seq<Vec<u32>>, n: int, sh: u32, pi: Seq<int>, pi2: Seq<int>, gst: Seq<int>,
    gp: Seq<int>, pos: Seq<usize>, acols: Seq<Vec<SVal<'static>>>, pos2: Seq<usize>, acols2: Seq<Vec<SVal<'static>>>,
    done: spec_fn(int) -> bool, b: int, p: int, vals: Seq<SVal<'static>>)
    requires
        n < 0x1_0000_0000,
        asm_ok(pl, iv, n, sh, pi, gst, gp, pos, acols, done),
        pi.len() < b,
        pi2.len() == b,
        forall|y: int| 0 <= y < pi.len() ==> #[trigger] pi2[y] == pi[y],
        forall|y: int| pi.len() <= y < b ==> 0 <= #[trigger] pi2[y] < n && tgood(pl, ids_tuple(iv, pi2[y]))
            && hpart(hhash(pl.keys@, ids_tuple(iv, pi2[y])), sh) == p,
        done(p),
        forall|y1: int, y2: int| 0 <= y1 < b && pi.len() <= y2 < b && y1 != y2 ==> #[trigger] pi2[y1] != #[trigger] pi2[y2],
        pos2 == pos.push(pi2[pi.len() as int] as usize),
        forall|y: int| pi.len() <= y < b ==> #[trigger] hkrow(pl.keys@, ids_tuple(iv, pi2[y]))
            == hkrow(pl.keys@, ids_tuple(iv, pi2[pi.len() as int])),
        forall|o: int| 0 <= o < pos.len() ==> hkrow(pl.keys@, ids_tuple(iv, #[trigger] pos[o] as int))
            != hkrow(pl.keys@, ids_tuple(iv, pi2[pi.len() as int])),
        vals.len() == pl.na,
        acols2.len() == pl.na,
        forall|j: int| 0 <= j < pl.na ==> (#[trigger] acols2[j])@ == acols[j]@.push(vals[j]),
        forall|j: int| 0 <= j < pl.na ==> #[trigger] gval_ok(pl, iv, pi2, pi.len() as int, b, j, vals[j]),
    ensures
        asm_ok(pl, iv, n, sh, pi2, gst.push(b), gp.push(p), pos2, acols2, done),
{
    let a = pi.len() as int;
    let G = pos.len() as int;
    lemma_add_pi(pl, iv, n, sh, pi, pi2, done, b, p);
    lemma_add_gst(gst, G, a, b);
    lemma_add_keys(pl, iv, n, sh, pi, pi2, gst, gp, pos, pos2, done, b, p);
    lemma_add_vals(pl, iv, pi, pi2, gst, acols, acols2, G, b, vals);
}

proof fn lemma_add_gst(gst: Seq<int>, G: int, a: int, b: int)
    requires asm_gst(gst, G, a), a < b, 0 <= G,
    ensures asm_gst(gst.push(b), G + 1, b),
{
    reveal(asm_gst);
    let gst2 = gst.push(b);
    assert(gst2.len() == gst.len() + 1 && 0 <= G < gst.len());
    assert(gst2[0] == gst[0]);
    assert(gst2[G] == gst[G]);
    assert(gst2[G + 1] == b);
    assert forall|o: int| 0 <= o < G + 1 implies #[trigger] gst2[o] < gst2[o + 1] by {
        if o < G {
            assert(gst2[o] == gst[o] && gst2[o + 1] == gst[o + 1]);
        }
    }
}

proof fn lemma_add_pi(pl: HPlan, iv: Seq<Vec<u32>>, n: int, sh: u32, pi: Seq<int>, pi2: Seq<int>, done: spec_fn(int) -> bool,
    b: int, p: int)
    requires
        asm_pi(pl, iv, n, sh, pi, done),
        pi.len() < b,
        pi2.len() == b,
        forall|y: int| 0 <= y < pi.len() ==> #[trigger] pi2[y] == pi[y],
        forall|y: int| pi.len() <= y < b ==> 0 <= #[trigger] pi2[y] < n && tgood(pl, ids_tuple(iv, pi2[y]))
            && hpart(hhash(pl.keys@, ids_tuple(iv, pi2[y])), sh) == p,
        done(p),
        forall|y1: int, y2: int| 0 <= y1 < b && pi.len() <= y2 < b && y1 != y2 ==> #[trigger] pi2[y1] != #[trigger] pi2[y2],
    ensures asm_pi(pl, iv, n, sh, pi2, done),
{
    reveal(asm_pi);
    let a = pi.len() as int;
    assert forall|y1: int, y2: int| 0 <= y1 < b && 0 <= y2 < b && y1 != y2 implies #[trigger] pi2[y1] != #[trigger] pi2[y2] by {
        if y1 < a && y2 < a {
            assert(pi2[y1] == pi[y1] && pi2[y2] == pi[y2]);
        } else if y1 >= a {
            assert(pi2[y2] != pi2[y1]);
        }
    }
    assert forall|y: int| 0 <= y < b implies 0 <= #[trigger] pi2[y] < n && tgood(pl, ids_tuple(iv, pi2[y]))
        && done(hpart(hhash(pl.keys@, ids_tuple(iv, pi2[y])), sh)) by {
        if y < a {
            assert(pi2[y] == pi[y]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_add_keys(pl: HPlan, iv: Seq<Vec<u32>>, n: int, sh: u32, pi: Seq<int>, pi2: Seq<int>, gst: Seq<int>,
    gp: Seq<int>, pos: Seq<usize>, pos2: Seq<usize>, done: spec_fn(int) -> bool, b: int, p: int)
    requires
        n < 0x1_0000_0000,
        asm_gst(gst, pos.len() as int, pi.len() as int),
        gp.len() == pos.len(),
        asm_keys(pl, iv, sh, pi, gst, gp, pos, done),
        pi.len() < b,
        pi2.len() == b,
        forall|y: int| 0 <= y < pi.len() ==> #[trigger] pi2[y] == pi[y],
        forall|y: int| pi.len() <= y < b ==> 0 <= #[trigger] pi2[y] < n && tgood(pl, ids_tuple(iv, pi2[y]))
            && hpart(hhash(pl.keys@, ids_tuple(iv, pi2[y])), sh) == p,
        done(p),
        pos2 == pos.push(pi2[pi.len() as int] as usize),
        forall|y: int| pi.len() <= y < b ==> #[trigger] hkrow(pl.keys@, ids_tuple(iv, pi2[y]))
            == hkrow(pl.keys@, ids_tuple(iv, pi2[pi.len() as int])),
        forall|o: int| 0 <= o < pos.len() ==> hkrow(pl.keys@, ids_tuple(iv, #[trigger] pos[o] as int))
            != hkrow(pl.keys@, ids_tuple(iv, pi2[pi.len() as int])),
    ensures asm_keys(pl, iv, sh, pi2, gst.push(b), gp.push(p), pos2, done),
{
    reveal(asm_keys);
    reveal(asm_gst);
    let a = pi.len() as int;
    let G = pos.len() as int;
    let gst2 = gst.push(b);
    let gp2 = gp.push(p);
    assert(0 <= pi2[a] < n);
    assert(pos2[G] as int == pi2[a]);
    assert forall|o: int| 0 <= o < G + 1 implies (#[trigger] pos2[o]) as int == pi2[gst2[o]] by {
        if o < G {
            assert(pos2[o] == pos[o]);
            lemma_starts(gst, G, o);
        }
    }
    assert forall|o: int, y: int| 0 <= o < G + 1 && gst2[o] <= y < gst2[o + 1] implies
        #[trigger] hkrow(pl.keys@, ids_tuple(iv, pi2[y])) == hkrow(pl.keys@, ids_tuple(iv, #[trigger] pos2[o] as int)) by {
        if o < G {
            assert(pos2[o] == pos[o]);
            lemma_starts(gst, G, o);
            lemma_starts_le(gst, G, o + 1);
            assert(pi2[y] == pi[y]);
        }
    }
    assert forall|o1: int, o2: int| 0 <= o1 < G + 1 && 0 <= o2 < G + 1 && o1 != o2 implies
        hkrow(pl.keys@, ids_tuple(iv, #[trigger] pos2[o1] as int)) != hkrow(pl.keys@, ids_tuple(iv, #[trigger] pos2[o2] as int)) by {
        if o1 < G && o2 < G {
            assert(pos2[o1] == pos[o1] && pos2[o2] == pos[o2]);
        } else if o1 < G {
            assert(pos2[o1] == pos[o1]);
        } else {
            assert(pos2[o2] == pos[o2]);
        }
    }
    assert forall|o: int| 0 <= o < G + 1 implies done(#[trigger] gp2[o]) && hpart(hhash(pl.keys@, ids_tuple(iv, pos2[o] as int)), sh) == gp2[o] by {
        if o < G {
            assert(gp2[o] == gp[o] && pos2[o] == pos[o]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_add_vals(pl: HPlan, iv: Seq<Vec<u32>>, pi: Seq<int>, pi2: Seq<int>, gst: Seq<int>, acols: Seq<Vec<SVal<'static>>>,
    acols2: Seq<Vec<SVal<'static>>>, G: int, b: int, vals: Seq<SVal<'static>>)
    requires
        asm_gst(gst, G, pi.len() as int),
        asm_vals(pl, iv, pi, gst, acols, G),
        pi.len() < b,
        forall|y: int| 0 <= y < pi.len() ==> #[trigger] pi2[y] == pi[y],
        vals.len() == pl.na,
        acols2.len() == pl.na,
        forall|j: int| 0 <= j < pl.na ==> (#[trigger] acols2[j])@ == acols[j]@.push(vals[j]),
        forall|j: int| 0 <= j < pl.na ==> #[trigger] gval_ok(pl, iv, pi2, pi.len() as int, b, j, vals[j]),
    ensures asm_vals(pl, iv, pi2, gst.push(b), acols2, G + 1),
{
    reveal(asm_vals);
    reveal(asm_gst);
    let gst2 = gst.push(b);
    let a = pi.len() as int;
    assert forall|j: int| 0 <= j < pl.na implies (#[trigger] acols2[j])@.len() == G + 1 by {}
    assert forall|j: int, o: int| 0 <= j < pl.na && 0 <= o < G + 1 implies #[trigger] gval_ok(pl, iv, pi2, gst2[o], gst2[o + 1], j, acols2[j]@[o]) by {
        if o < G {
            assert(acols2[j]@[o] == acols[j]@[o]);
            assert(gval_ok(pl, iv, pi, gst[o], gst[o + 1], j, acols[j]@[o]));
            lemma_starts(gst, G, o);
            lemma_starts_le(gst, G, o + 1);
            assert(gvals(pl, iv, pi, j, gst[o], gst[o + 1]) =~= gvals(pl, iv, pi2, j, gst[o], gst[o + 1]));
        } else {
            assert(acols2[j]@[o] == vals[j]);
        }
    }
}

proof fn lemma_starts(gst: Seq<int>, G: int, o: int)
    requires gst.len() == G + 1, gst[0] == 0, forall|x: int| 0 <= x < G ==> #[trigger] gst[x] < gst[x + 1], 0 <= o < G,
    ensures 0 <= gst[o] < gst[G],
    decreases G - o,
{
    lemma_starts_ge(gst, G, o);
    if o + 1 < G {
        lemma_starts(gst, G, o + 1);
    }
}

proof fn lemma_starts_ge(gst: Seq<int>, G: int, o: int)
    requires gst.len() == G + 1, gst[0] == 0, forall|x: int| 0 <= x < G ==> #[trigger] gst[x] < gst[x + 1], 0 <= o <= G,
    ensures 0 <= gst[o],
    decreases o,
{
    if o > 0 {
        lemma_starts_ge(gst, G, o - 1);
    }
}

proof fn lemma_starts_le(gst: Seq<int>, G: int, o: int)
    requires gst.len() == G + 1, gst[0] == 0, forall|x: int| 0 <= x < G ==> #[trigger] gst[x] < gst[x + 1], 0 <= o <= G,
    ensures gst[o] <= gst[G],
    decreases G - o,
{
    if o < G {
        lemma_starts_le(gst, G, o + 1);
    }
}

// =========================================================================================== the driver

proof fn lemma_starts_idx(gst: Seq<int>, G: int, o: int)
    requires gst.len() == G + 1, gst[0] == 0, forall|x: int| 0 <= x < G ==> #[trigger] gst[x] < gst[x + 1], 0 <= o <= G,
    ensures o <= gst[o],
    decreases o,
{
    if o > 0 {
        lemma_starts_idx(gst, G, o - 1);
    }
}

proof fn lemma_starts_mono(gst: Seq<int>, G: int, x: int, y: int)
    requires gst.len() == G + 1, forall|z: int| 0 <= z < G ==> #[trigger] gst[z] < gst[z + 1], 0 <= x <= y <= G,
    ensures gst[x] <= gst[y],
    decreases y - x,
{
    if x < y {
        lemma_starts_mono(gst, G, x + 1, y);
    }
}

proof fn lemma_run_from(gst: Seq<int>, G: int, q: int, x: int) -> (o: int)
    requires
        gst.len() == G + 1,
        forall|z: int| 0 <= z < G ==> #[trigger] gst[z] < gst[z + 1],
        0 <= x < G,
        gst[x] <= q < gst[G],
    ensures 0 <= o < G, gst[o] <= q < gst[o + 1],
    decreases G - x,
{
    if q < gst[x + 1] {
        x
    } else {
        if x + 1 == G {
            assert(false);
        }
        lemma_run_from(gst, G, q, x + 1)
    }
}

proof fn lemma_pos_good(pl: HPlan, iv: Seq<Vec<u32>>, n: int, sh: u32, pi: Seq<int>, gst: Seq<int>, gp: Seq<int>,
    pos: Seq<usize>, acols: Seq<Vec<SVal<'static>>>, done: spec_fn(int) -> bool)
    requires asm_ok(pl, iv, n, sh, pi, gst, gp, pos, acols, done),
    ensures
        pos.len() <= pi.len(),
        forall|o: int| 0 <= o < pos.len() ==> (#[trigger] pos[o] as int) < n && tgood(pl, ids_tuple(iv, pos[o] as int)),
{
    reveal(asm_pi);
    reveal(asm_gst);
    reveal(asm_keys);
    let G = pos.len() as int;
    lemma_starts_idx(gst, G, G);
    assert forall|o: int| 0 <= o < G implies (#[trigger] pos[o] as int) < n && tgood(pl, ids_tuple(iv, pos[o] as int)) by {
        lemma_starts(gst, G, o);
        assert(pos[o] as int == pi[gst[o]]);
    }
}

pub open spec fn arow(acols: Seq<Vec<SVal<'static>>>, na: int, o: int) -> Row {
    Seq::new(na as nat, |j: int| acols[j]@[o]@)
}

/// Pass 1 on up to `workers` threads: the list cut into consecutive chunks (`None`: a chunk failed).
#[verifier::spinoff_prover]
fn hg_pass1(pl: &Arc<HPlan>, ids: &Arc<Vec<Vec<u32>>>, n: usize, np: usize, sh: u32, workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<Vec<HChunk>>)
    requires
        hplan_wf(**pl),
        ids_len_ok((**ids)@, n as int),
        (**ids)@.len() == pl.nin,
        n < 0x1_0000_0000,
        1 <= np <= 0x1000,
        sh < 64,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(o) ==> outs_ok(**pl, (**ids)@, n as int, np as int, sh, o@),
{
    let pr: &HPlan = &**pl;
    let mut nt: usize = n / HCH;
    if nt > workers {
        nt = workers;
    }
    if nt < 1 {
        nt = 1;
    }
    let cs0: usize = n / nt;
    let cs: usize = if cs0 < n { cs0 + 1 } else { n };
    let ne = pr.ev.len();
    let span = pr.span;
    let mut tasks: Vec<HTask1> = Vec::new();
    let mut lo: usize = 0;
    let mut q: usize = 0;
    while q < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            q <= nt,
            lo <= n,
            tasks@.len() == q,
            *pr == **pl,
            hplan_wf(**pl),
            ids_len_ok((**ids)@, n as int),
            (**ids)@.len() == pl.nin,
            n < 0x1_0000_0000,
            1 <= np <= 0x1000,
            sh < 64,
            ne == pl.ev@.len(),
            ne <= 0x100,
            span == pl.span,
            forall|t: int| 0 <= t < q ==> (#[trigger] tasks@[t]).pre() && *tasks@[t].plan == **pl
                && (*tasks@[t].ids)@ == (**ids)@ && tasks@[t].np == np && tasks@[t].sh == sh && tasks@[t].n == n
                && tasks@[t].hi <= lo,
            forall|t1: int, t2: int| 0 <= t1 < t2 < q ==> (#[trigger] tasks@[t1]).hi <= (#[trigger] tasks@[t2]).lo,
        decreases nt - q,
    {
        let hi = if q + 1 == nt || n - lo <= cs { n } else { lo + cs };
        let len = hi - lo;
        if !crate::agent::support::checked_arithmetic::mul_fits(ne, len) {
            return None;
        }
        let nl: usize = ne * len;
        let task = HTask1 {
            plan: pl.clone(), ids: ids.clone(), n, lo, hi, np, sh,
            stk: padded(span, 0i64), hs: zv_u64(len), xs: zv_i64(len), av: zv_i64(nl),
            pq: zv_u32(len), ph: zv_u64(len), px: zv_i64(len), pa: zv_i64(nl),
            off: padded(np + 1, 0usize), fill: padded(np, 0usize),
        };
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            assert forall|t1: int, t2: int| 0 <= t1 < t2 < q + 1 implies (#[trigger] tasks@[t1]).hi <= (#[trigger] tasks@[t2]).lo by {
                assert(tasks@[t1] == t0[t1]);
                if t2 < q {
                    assert(tasks@[t2] == t0[t2]);
                }
            }
            assert forall|t: int| 0 <= t < q + 1 implies (#[trigger] tasks@[t]).pre() && *tasks@[t].plan == **pl
                && (*tasks@[t].ids)@ == (**ids)@ && tasks@[t].np == np && tasks@[t].sh == sh && tasks@[t].n == n
                && tasks@[t].hi <= hi by {
                if t < q {
                    assert(tasks@[t] == t0[t]);
                }
            }
        }
        lo = hi;
        q = q + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut t: usize = 0;
    while t < outs.len()
        invariant
            t <= outs@.len(),
            outs@.len() == ts.len(),
            forall|x: int| 0 <= x < t ==> (#[trigger] outs@[x]).ok,
        decreases outs@.len() - t,
    {
        if !outs[t].ok {
            return None;
        }
        t = t + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < outs@.len() implies (#[trigger] outs@[x]).ok
            && chunk_ok(**pl, (**ids)@, np as int, sh, outs@[x]) && outs@[x].hi <= n by {
            assert(ts[x].post(outs@[x]));
            assert(ts[x].pre());
        }
        assert forall|x1: int, x2: int| 0 <= x1 < x2 < outs@.len() implies (#[trigger] outs@[x1]).hi <= (#[trigger] outs@[x2]).lo by {
            assert(ts[x1].post(outs@[x1]));
            assert(ts[x2].post(outs@[x2]));
            assert(ts[x1].hi <= ts[x2].lo);
        }
    }
    Some(outs)
}

/// The entries per partition over the chunks, and the largest.
fn hg_sizes(outs: &Vec<HChunk>, np: usize, n: usize) -> (r: Option<(Vec<usize>, usize)>)
    requires np < usize::MAX,
    ensures
        r matches Some((s, cap)) ==> s@.len() == np && cap <= n && forall|p: int| 0 <= p < np ==> #[trigger] s@[p] <= cap,
{
    let mut sizes: Vec<usize> = padded(np, 0usize);
    let mut t: usize = 0;
    while t < outs.len()
        invariant
            np < usize::MAX,
            sizes@.len() == np,
            t <= outs@.len(),
            forall|p: int| 0 <= p < np ==> #[trigger] sizes@[p] <= n,
        decreases outs@.len() - t,
    {
        let c = &outs[t];
        if c.off.len() != np + 1 {
            return None;
        }
        let mut p: usize = 0;
        while p < np
            invariant
                np < usize::MAX,
                sizes@.len() == np,
                c.off@.len() == np + 1,
                p <= np,
                forall|p2: int| 0 <= p2 < np ==> #[trigger] sizes@[p2] <= n,
            decreases np - p,
        {
            let a = c.off[p];
            let b = c.off[p + 1];
            if b < a || b - a > n - sizes[p] {
                return None;
            }
            sizes[p] = sizes[p] + (b - a);
            p = p + 1;
        }
        t = t + 1;
    }
    let mut cap: usize = 0;
    let mut p3: usize = 0;
    while p3 < np
        invariant
            sizes@.len() == np,
            p3 <= np,
            cap <= n,
            forall|p2: int| 0 <= p2 < np ==> #[trigger] sizes@[p2] <= n,
            forall|p2: int| 0 <= p2 < p3 ==> #[trigger] sizes@[p2] <= cap,
        decreases np - p3,
    {
        if sizes[p3] > cap {
            cap = sizes[p3];
        }
        p3 = p3 + 1;
    }
    Some((sizes, cap))
}

/// The key values of group `g` of a partition, decoded from its words (`kw_ok`) and appended to the key columns
/// (`None`: a value outside the representation); the word slot of the next group.
#[verifier::spinoff_prover]
fn hg_keys(pl: &HPlan, x: &HPart, g: usize, rep: usize, ks: usize, kc: &mut Vec<Vec<SVal<'static>>>,
    Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(pos): Ghost<Seq<usize>>) -> (r: Option<usize>)
    requires
        hplan_wf(*pl),
        g < x.ng,
        rep as int == x.buf.rq@[g as int] as int,
        hkeys_in(pl.keys@, ids_tuple(iv, rep as int)),
        forall|g2: int, kp2: int| 0 <= g2 < x.ng && 0 <= kp2 < pl.keys@.len() ==> #[trigger] kw_ok(*pl, iv, x.buf.rq@, x.buf.kw@, g2, kp2),
        ks == kslot(g as int, 0, pl.keys@.len() as int),
        asm_kc(*pl, iv, pos, old(kc)@),
    ensures
        r matches Some(ks2) ==> ks2 == kslot(g + 1, 0, pl.keys@.len() as int)
            && asm_kc(*pl, iv, pos.push(rep), final(kc)@) && final(kc)@.len() == pl.keys@.len(),
{
    let nk = pl.keys.len();
    let ng = x.ng;
    let mut ks = ks;
    let ghost kcb = kc@;
    proof {
        reveal(asm_kc);
    }
    let ghost tr = ids_tuple(iv, rep as int);
    let _kwl = x.buf.kw.len();
    let ghost mut kvs: Seq<SVal<'static>> = Seq::empty();
    let mut kp: usize = 0;
    while kp < nk
        invariant
            hplan_wf(*pl),
            nk == pl.keys@.len(),
            g < ng,
            ng == x.ng,
            rep as int == x.buf.rq@[g as int] as int,
            tr == ids_tuple(iv, rep as int),
            hkeys_in(pl.keys@, tr),
            forall|g2: int, kp2: int| 0 <= g2 < x.ng && 0 <= kp2 < nk ==> #[trigger] kw_ok(*pl, iv, x.buf.rq@, x.buf.kw@, g2, kp2),
            ks == kslot(g as int, kp as int, nk as int),
            x.buf.kw@.len() <= usize::MAX,
            kc@.len() == nk,
            kcb.len() == nk,
            kvs.len() == kp,
            kp <= nk,
            forall|k2: int| 0 <= k2 < kp ==> (#[trigger] kc@[k2])@ == kcb[k2]@.push(kvs[k2]),
            forall|k2: int| kp <= k2 < nk ==> #[trigger] kc@[k2] == kcb[k2],
            forall|k2: int| 0 <= k2 < kp ==> sval_ok(#[trigger] kvs[k2]) && kvs[k2]@ == hval(pl.keys@[k2], tr),
        decreases nk - kp,
    {
        let hk = &pl.keys[kp];
        proof {
            reveal(hkeys_wf);
            assert(kw_ok(*pl, iv, x.buf.rq@, x.buf.kw@, g as int, kp as int));
            assert(hkey_wf(pl.keys@[kp as int]));
        }
        let w0 = x.buf.kw[ks];
        let w1 = x.buf.kw[ks + 1];
        let v = match kdec(&hk.col, w0, w1, Ghost(tr[hk.k as int] as int), Ghost(hk.len as int)) {
            Some(v) => v,
            None => { return None; },
        };
        kc[kp].push(v);
        proof {
            let kv0 = kvs;
            kvs = kvs.push(v);
            assert forall|k2: int| 0 <= k2 < kp + 1 implies (#[trigger] kc@[k2])@ == kcb[k2]@.push(kvs[k2]) by {
                if k2 < kp {
                    assert(kvs[k2] == kv0[k2]);
                }
            }
            assert forall|k2: int| 0 <= k2 < kp + 1 implies sval_ok(#[trigger] kvs[k2]) && kvs[k2]@ == hval(pl.keys@[k2], tr) by {
                if k2 < kp {
                    assert(kvs[k2] == kv0[k2]);
                }
            }
        }
        ks = ks + 2;
        kp = kp + 1;
    }
    proof {
        crate::agent::aggregation::general_group_by::lemma_grid_succ(g as int, nk as int);
        lemma_kc_add(*pl, iv, pos, kcb, pos.push(rep), kc@, rep, kvs);
    }
    Some(ks)
}

/// Partition `p`'s groups (pass 2's `x`) appended after the groups so far, the order `pi` extended by its scan order;
/// the new ghosts (`None`: an aggregate value outside the representation).
#[verifier::spinoff_prover]
pub fn hg_append(pl: &HPlan, aggs: &Vec<EAgg>, x: &HPart, m: usize, pos: &mut Vec<usize>, acols: &mut Vec<Vec<SVal<'static>>>,
    kc: &mut Vec<Vec<SVal<'static>>>, wk: bool, Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(n): Ghost<int>, Ghost(p): Ghost<int>, Ghost(sh): Ghost<u32>,
    Ghost(pi): Ghost<Seq<int>>, Ghost(gst): Ghost<Seq<int>>, Ghost(gp): Ghost<Seq<int>>,
    Ghost(done): Ghost<spec_fn(int) -> bool>, Ghost(d2): Ghost<spec_fn(int) -> bool>)
    -> (r: Option<Ghost<(Seq<int>, Seq<int>, Seq<int>)>>)
    requires
        hplan_wf(*pl),
        pl.av@ == view_aggs(aggs@),
        n < 0x1_0000_0000,
        part_ok(*pl, iv, n, p, sh, m as int, x.ng as int, x.src@, x.gst@, x.buf.rq@,
            x.buf.gc@, x.buf.ga@, x.buf.gd@),
        asm_ok(*pl, iv, n, sh, pi, gst, gp, old(pos)@, old(acols)@, done),
        wk ==> asm_kc(*pl, iv, old(pos)@, old(kc)@),
        old(kc)@.len() == pl.keys@.len(),
        forall|g: int, kp: int| 0 <= g < x.ng && 0 <= kp < pl.keys@.len() ==> #[trigger] kw_ok(*pl, iv, x.buf.rq@, x.buf.kw@, g, kp),
        !done(p),
        forall|y: int| #[trigger] d2(y) == (done(y) || y == p),
    ensures
        r matches Some(g) ==> g@.0.len() == pi.len() + m
            && asm_ok(*pl, iv, n, sh, g@.0, g@.1, g@.2, final(pos)@, final(acols)@, d2)
            && (wk ==> asm_kc(*pl, iv, final(pos)@, final(kc)@)) && final(kc)@.len() == pl.keys@.len(),
{
    let ghost src = x.src@;
    let ghost pg = x.gst@;
    let ghost a0 = pi.len() as int;
    let ghost g0 = pos@.len() as int;
    let ghost pos0 = pos@;
    let ng = x.ng;
    let na = pl.na;
    let nk = pl.keys.len();
    proof {
        reveal(asm_kc);
        lemma_pos_good(*pl, iv, n, sh, pi, gst, gp, pos@, acols@, done);
        lemma_asm_mono(*pl, iv, n, sh, pi, gst, gp, pos@, acols@, done, d2);
        reveal(asm_pi);
        reveal(asm_keys);
        assert forall|y: int| 0 <= y < a0 implies hpart(hhash(pl.keys@, ids_tuple(iv, #[trigger] pi[y])), sh) != p by {}
        assert forall|o: int| 0 <= o < g0 implies hpart(hhash(pl.keys@, ids_tuple(iv, #[trigger] pos0[o] as int)), sh) != p by {
            assert(done(gp[o]));
        }
        assert(pi + src.take(pg[0]) =~= pi);
    }
    let ghost mut pic: Seq<int> = pi;
    let ghost mut gstc: Seq<int> = gst;
    let ghost mut gpc: Seq<int> = gp;
    let mut g: usize = 0;
    let mut ks: usize = 0;
    while g < ng
        invariant
            hplan_wf(*pl),
            pl.av@ == view_aggs(aggs@),
            n < 0x1_0000_0000,
            na == pl.na,
            nk == pl.keys@.len(),
            wk ==> ks == kslot(g as int, 0, nk as int),
            forall|g2: int, kp: int| 0 <= g2 < x.ng && 0 <= kp < nk ==> #[trigger] kw_ok(*pl, iv, x.buf.rq@, x.buf.kw@, g2, kp),
            wk ==> asm_kc(*pl, iv, pos@, kc@),
            kc@.len() == nk,
            ng == x.ng,
            g <= ng,
            src == x.src@,
            pg == x.gst@,
            part_ok(*pl, iv, n, p, sh, m as int, ng as int, src, pg, x.buf.rq@, x.buf.gc@, x.buf.ga@, x.buf.gd@),
            a0 == pi.len(),
            g0 == pos0.len(),
            pic == pi + src.take(pg[g as int]),
            pos@.len() == g0 + g,
            forall|o: int| 0 <= o < g0 ==> #[trigger] pos@[o] == pos0[o],
            forall|g2: int| 0 <= g2 < g ==> #[trigger] pos@[g0 + g2] as int == x.buf.rq@[g2] as int,
            forall|y: int| 0 <= y < a0 ==> hpart(hhash(pl.keys@, ids_tuple(iv, #[trigger] pi[y])), sh) != p,
            forall|o: int| 0 <= o < g0 ==> hpart(hhash(pl.keys@, ids_tuple(iv, #[trigger] pos0[o] as int)), sh) != p,
            forall|o: int| 0 <= o < g0 ==> tgood(*pl, ids_tuple(iv, #[trigger] pos0[o] as int)),
            d2(p),
            asm_ok(*pl, iv, n, sh, pic, gstc, gpc, pos@, acols@, d2),
        decreases ng - g,
    {
        let ghost a = pg[g as int];
        let ghost b = pg[g + 1];
        proof {
            lemma_starts_ge(pg, ng as int, g as int);
            lemma_starts_le(pg, ng as int, g + 1);
            assert(a < b);
            assert((g as int) * (na as int) + (na as int) <= (ng as int) * (na as int)) by (nonlinear_arith)
                requires (g as int) < (ng as int), (na as int) >= 0;
            assert(grp_ok(*pl, iv, src, pg[g as int], pg[g + 1], x.buf.rq@[g as int] as int, x.buf.gc@[g as int] as int,
                x.buf.ga@, g * pl.na, x.buf.gd@[g as int] as int));
        }
        let ghost posb = pos@;
        let ghost acb = acols@;
        let ghost kcb = kc@;
        proof {
            reveal(asm_vals);
            reveal(asm_kc);
        }
        let rep = x.buf.rq[g] as usize;
        pos.push(rep);
        let ghost mut vs: Seq<SVal<'static>> = Seq::empty();
        let mut j: usize = 0;
        while j < na
            invariant
                hplan_wf(*pl),
                pl.av@ == view_aggs(aggs@),
                na == pl.na,
                g < ng,
                ng == x.ng,
                (g as int) * (na as int) + (na as int) <= x.buf.ga@.len(),
                g < x.buf.gc@.len(), g < x.buf.gd@.len(),
                grp_ok(*pl, iv, src, a, b, x.buf.rq@[g as int] as int, x.buf.gc@[g as int] as int, x.buf.ga@, g * pl.na,
                    x.buf.gd@[g as int] as int),
                acols@.len() == na,
                acb.len() == na,
                vs.len() == j,
                j <= na,
                forall|j2: int| 0 <= j2 < j ==> (#[trigger] acols@[j2])@ == acb[j2]@.push(vs[j2]),
                forall|j2: int| j <= j2 < na ==> #[trigger] acols@[j2] == acb[j2],
                forall|j2: int| 0 <= j2 < j ==> #[trigger] gval_ok(*pl, iv, src, a, b, j2, vs[j2]),
            decreases na - j,
        {
            let v = match grp_val(pl, aggs, &x.buf, g, j, Ghost(iv), Ghost(src), Ghost(a), Ghost(b)) {
                Some(v) => v,
                None => { return None; },
            };
            acols[j].push(v);
            proof {
                let vs0 = vs;
                vs = vs.push(v);
                assert forall|j2: int| 0 <= j2 < j + 1 implies (#[trigger] acols@[j2])@ == acb[j2]@.push(vs[j2]) by {
                    if j2 < j {
                        assert(vs[j2] == vs0[j2]);
                    }
                }
                assert forall|j2: int| 0 <= j2 < j + 1 implies #[trigger] gval_ok(*pl, iv, src, a, b, j2, vs[j2]) by {
                    if j2 < j {
                        assert(vs[j2] == vs0[j2]);
                    }
                }
            }
            j = j + 1;
        }
        let ghost vals = vs;
        proof {
            reveal(grp_ok);
            assert(x.buf.rq@[g as int] as int == src[a]);
            assert(tgood(*pl, ids_tuple(iv, rep as int)));
            reveal(tgood);
            reveal(hkeys_wf);
        }
        if wk {
            ks = match hg_keys(pl, x, g, rep, ks, kc, Ghost(iv), Ghost(posb)) {
                Some(k) => k,
                None => { return None; },
            };
        }
        proof {
            reveal(grp_ok);
            let b2 = a0 + b;
            let pi2 = pi + src.take(b);
            let al = pic.len() as int;
            assert(al == a0 + a);
            assert(pi2.len() == b2);
            assert forall|y: int| 0 <= y < al implies #[trigger] pi2[y] == pic[y] by {}
            assert forall|y: int| a0 <= y < b2 implies #[trigger] pi2[y] == src[y - a0] by {}
            assert forall|y: int| al <= y < b2 implies 0 <= #[trigger] pi2[y] < n && tgood(*pl, ids_tuple(iv, pi2[y]))
                && hpart(hhash(pl.keys@, ids_tuple(iv, pi2[y])), sh) == p by {
                assert(pi2[y] == src[y - a0]);
            }
            assert forall|y1: int, y2: int| 0 <= y1 < b2 && al <= y2 < b2 && y1 != y2 implies #[trigger] pi2[y1] != #[trigger] pi2[y2] by {
                assert(pi2[y2] == src[y2 - a0]);
                if y1 < a0 {
                    assert(pi2[y1] == pi[y1]);
                } else {
                    assert(pi2[y1] == src[y1 - a0]);
                }
            }
            assert(pi2[al] == src[a]);
            assert(x.buf.rq@[g as int] as int == src[a]);
            assert(pos@ =~= posb.push(pi2[al] as usize));
            assert forall|y: int| al <= y < b2 implies #[trigger] hkrow(pl.keys@, ids_tuple(iv, pi2[y]))
                == hkrow(pl.keys@, ids_tuple(iv, pi2[al])) by {
                assert(pi2[y] == src[y - a0]);
            }
            assert forall|o: int| 0 <= o < posb.len() implies hkrow(pl.keys@, ids_tuple(iv, #[trigger] posb[o] as int))
                != hkrow(pl.keys@, ids_tuple(iv, pi2[al])) by {
                if o < g0 {
                    assert(posb[o] == pos0[o]);
                    assert(hpart(hhash(pl.keys@, ids_tuple(iv, src[a])), sh) == p);
                    assert(tgood(*pl, ids_tuple(iv, pos0[o] as int)));
                    assert(tgood(*pl, ids_tuple(iv, src[a])));
                    reveal(tgood);
                    if hkrow(pl.keys@, ids_tuple(iv, pos0[o] as int)) == hkrow(pl.keys@, ids_tuple(iv, src[a])) {
                        crate::agent::aggregation::hash::stored_key_hashing::lemma_hhash_eq(pl.keys@, ids_tuple(iv, pos0[o] as int), ids_tuple(iv, src[a]));
                    }
                } else {
                    let g2 = o - g0;
                    assert(posb[g0 + g2] as int == x.buf.rq@[g2] as int);
                    assert(hkrow(pl.keys@, ids_tuple(iv, x.buf.rq@[g2] as int)) != hkrow(pl.keys@, ids_tuple(iv, x.buf.rq@[g as int] as int)));
                }
            }
            assert forall|j2: int| 0 <= j2 < pl.na implies #[trigger] gval_ok(*pl, iv, pi2, al, b2, j2, vals[j2]) by {
                assert(gval_ok(*pl, iv, src, a, b, j2, vals[j2]));
                assert forall|y: int| a <= y < b implies #[trigger] pi2[a0 + y] == src[y] by {
                    assert(pi2[a0 + y] == src[a0 + y - a0]);
                }
                lemma_gvals_shift(*pl, iv, src, pi2, j2, a, b, a0);
            }
            lemma_asm_add(*pl, iv, n, sh, pic, pi2, gstc, gpc, posb, acb, pos@, acols@, d2, b2, p, vals);
            pic = pi2;
            gstc = gstc.push(b2);
            gpc = gpc.push(p);
            assert forall|o: int| 0 <= o < g0 implies #[trigger] pos@[o] == pos0[o] by {
                assert(pos@[o] == posb[o]);
            }
            assert forall|g2: int| 0 <= g2 < g + 1 implies #[trigger] pos@[g0 + g2] as int == x.buf.rq@[g2] as int by {
                if g2 < g {
                    assert(pos@[g0 + g2] == posb[g0 + g2]);
                }
            }
        }
        g = g + 1;
    }
    proof {
        assert(pg[ng as int] == m);
    }
    Some(Ghost((pic, gstc, gpc)))
}

/// Groups reserved for up front in the assembled output.
pub const GRES: usize = 0x40_0000;

/// The groups of all partitions after both passes.
pub struct HAsm {
    pub pos: Vec<usize>,
    pub acols: Vec<Vec<SVal<'static>>>,
    pub kcols: Vec<Vec<SVal<'static>>>,
    pub pi: Ghost<Seq<int>>,
    pub gst: Ghost<Seq<int>>,
    pub gp: Ghost<Seq<int>>,
    pub done: Ghost<spec_fn(int) -> bool>,
}

/// Pass 2 in rounds of one task per partition (each worker's buffers reused), the groups appended partition by
/// partition (`None`: a task failed, or the partitions do not hold the list's `n` tuples).
#[verifier::spinoff_prover]
fn hg_pass2(pl: &Arc<HPlan>, ids: &Arc<Vec<Vec<u32>>>, oa: &Arc<Vec<HChunk>>, aggs: &Vec<EAgg>, n: usize, np: usize,
    sh: u32, sizes: &Vec<usize>, cap: usize, workers: usize, wk: bool, dispatch: &mut Dispatch) -> (r: Option<HAsm>)
    requires
        hplan_wf(**pl),
        pl.av@ == view_aggs(aggs@),
        ids_len_ok((**ids)@, n as int),
        n < 0x8000_0000,
        outs_ok(**pl, (**ids)@, n as int, np as int, sh, (**oa)@),
        1 <= np <= 0x1000,
        sizes@.len() == np,
        cap <= n,
        forall|p: int| 0 <= p < np ==> #[trigger] sizes@[p] <= cap,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(h) ==> h.pi@.len() == n
            && asm_ok(**pl, (**ids)@, n as int, sh, h.pi@, h.gst@, h.gp@, h.pos@, h.acols@, h.done@)
            && (wk ==> asm_kc(**pl, (**ids)@, h.pos@, h.kcols@)),
{
    let ghost iv = (**ids)@;
    let pr: &HPlan = &**pl;
    let ne = pr.ev.len();
    let na = pr.na;
    let nk = pr.keys.len();
    proof {
        assert(*pr == **pl);
        assert(ne <= 0x100);
        assert(na <= 0x100);
    }
    if !crate::agent::support::checked_arithmetic::mul_fits(ne, cap) || !crate::agent::support::checked_arithmetic::mul_fits(na, cap)
        || !crate::agent::support::checked_arithmetic::mul_fits(3 * nk, cap) {
        return None;
    }
    let nw = if np < workers { np } else { workers };
    let mut pool: Vec<HBuf> = Vec::new();
    let mut w: usize = 0;
    while w < nw
        invariant
            w <= nw,
            ne * cap <= usize::MAX,
            na * cap <= usize::MAX,
            nk < 0x100,
            (3 * nk) * cap <= usize::MAX,
            forall|i: int| 0 <= i < pool@.len() ==> hbuf_ok(#[trigger] pool@[i], cap as int, ne as int, na as int, nk as int),
        decreases nw - w,
    {
        let b = hbuf_new(cap, ne, na, nk);
        let ghost pool0 = pool@;
        pool.push(b);
        proof {
            assert forall|i: int| 0 <= i < pool@.len() implies hbuf_ok(#[trigger] pool@[i], cap as int, ne as int, na as int, nk as int) by {
                if i < pool0.len() {
                    assert(pool@[i] == pool0[i]);
                }
            }
        }
        w = w + 1;
    }
    // Room for the groups up front (no regrowth copies; untouched capacity costs no memory).
    let gres: usize = if n < GRES { n } else { GRES };
    let mut pos: Vec<usize> = Vec::with_capacity(gres);
    let mut acols: Vec<Vec<SVal<'static>>> = Vec::new();
    let mut j0: usize = 0;
    while j0 < na
        invariant j0 <= na, acols@.len() == j0, forall|j: int| 0 <= j < j0 ==> (#[trigger] acols@[j])@.len() == 0,
        decreases na - j0,
    {
        let ghost ac0 = acols@;
        acols.push(Vec::with_capacity(gres));
        proof {
            assert forall|j: int| 0 <= j < j0 + 1 implies (#[trigger] acols@[j])@.len() == 0 by {
                if j < j0 {
                    assert(acols@[j] == ac0[j]);
                }
            }
        }
        j0 = j0 + 1;
    }
    let mut kcols: Vec<Vec<SVal<'static>>> = Vec::new();
    let mut k0: usize = 0;
    while k0 < nk
        invariant k0 <= nk, kcols@.len() == k0, forall|k: int| 0 <= k < k0 ==> (#[trigger] kcols@[k])@.len() == 0,
        decreases nk - k0,
    {
        let ghost kc0 = kcols@;
        kcols.push(if wk { Vec::with_capacity(gres) } else { Vec::new() });
        proof {
            assert forall|k: int| 0 <= k < k0 + 1 implies (#[trigger] kcols@[k])@.len() == 0 by {
                if k < k0 {
                    assert(kcols@[k] == kc0[k]);
                }
            }
        }
        k0 = k0 + 1;
    }
    let ghost mut pi: Seq<int> = Seq::empty();
    let ghost mut gst: Seq<int> = seq![0int];
    let ghost mut gp: Seq<int> = Seq::empty();
    let ghost mut dfn: spec_fn(int) -> bool = |y: int| false;
    proof {
        reveal(asm_pi);
        reveal(asm_gst);
        reveal(asm_keys);
        reveal(asm_vals);
        assert(asm_ok(**pl, iv, n as int, sh, pi, gst, gp, pos@, acols@, dfn));
        reveal(asm_kc);
        assert(asm_kc(**pl, iv, pos@, kcols@));
    }
    let mut tot: usize = 0;
    let mut p0: usize = 0;
    while p0 < np
        invariant
            *pr == **pl,
            hplan_wf(**pl),
            pl.av@ == view_aggs(aggs@),
            ids_len_ok(iv, n as int),
            (**ids)@ == iv,
            n < 0x8000_0000,
            outs_ok(**pl, iv, n as int, np as int, sh, (**oa)@),
            1 <= np <= 0x1000,
            sizes@.len() == np,
            cap <= n,
            forall|p: int| 0 <= p < np ==> #[trigger] sizes@[p] <= cap,
            1 <= nw <= MAX_WORKERS,
            ne == pl.ev@.len(),
            na == pl.na,
            forall|i: int| 0 <= i < pool@.len() ==> hbuf_ok(#[trigger] pool@[i], cap as int, ne as int, na as int, nk as int),
            p0 <= np,
            tot == pi.len(),
            tot <= n,
            forall|y: int| #[trigger] dfn(y) ==> 0 <= y < p0,
            asm_ok(**pl, iv, n as int, sh, pi, gst, gp, pos@, acols@, dfn),
            wk ==> asm_kc(**pl, iv, pos@, kcols@),
            kcols@.len() == nk,
            nk == pl.keys@.len(),
        decreases np - p0,
    {
        let p1 = if np - p0 > nw { p0 + nw } else { np };
        let mut ts: Vec<HTask2> = Vec::new();
        let mut p = p0;
        while p < p1
            invariant
                hplan_wf(**pl),
                ids_len_ok(iv, n as int),
                (**ids)@ == iv,
                n < 0x8000_0000,
                outs_ok(**pl, iv, n as int, np as int, sh, (**oa)@),
                sizes@.len() == np,
                cap <= n,
                forall|p2: int| 0 <= p2 < np ==> #[trigger] sizes@[p2] <= cap,
                ne == pl.ev@.len(),
                na == pl.na,
                forall|i: int| 0 <= i < pool@.len() ==> hbuf_ok(#[trigger] pool@[i], cap as int, ne as int, na as int, nk as int),
                p0 <= p <= p1 <= np,
                nk == pl.keys@.len(),
                ts@.len() == p - p0,
                forall|i: int| 0 <= i < ts@.len() ==> (#[trigger] ts@[i]).pre() && ts@[i].p == p0 + i
                    && *ts@[i].plan == **pl && (*ts@[i].ids)@ == iv && ts@[i].n == n && ts@[i].np == np
                    && ts@[i].sh == sh && ts@[i].cap == cap && ts@[i].m == sizes@[p0 + i],
            decreases p1 - p,
        {
            let ghost pool0 = pool@;
            let buf = match pool.pop() {
                Some(b) => b,
                None => { return None; },
            };
            proof {
                assert(buf == pool0[pool0.len() - 1]);
                assert forall|i: int| 0 <= i < pool@.len() implies hbuf_ok(#[trigger] pool@[i], cap as int, ne as int, na as int, nk as int) by {
                    assert(pool@[i] == pool0[i]);
                }
            }
            let task = HTask2 { plan: pl.clone(), ids: ids.clone(), outs: oa.clone(), n, p, m: sizes[p], np, sh, cap, buf };
            let ghost ts0 = ts@;
            ts.push(task);
            proof {
                assert forall|i: int| 0 <= i < ts@.len() implies (#[trigger] ts@[i]).pre() && ts@[i].p == p0 + i
                    && *ts@[i].plan == **pl && (*ts@[i].ids)@ == iv && ts@[i].n == n && ts@[i].np == np
                    && ts@[i].sh == sh && ts@[i].cap == cap && ts@[i].m == sizes@[p0 + i] by {
                    if i < ts0.len() {
                        assert(ts@[i] == ts0[i]);
                    }
                }
            }
            p = p + 1;
        }
        let ghost tsg = ts@;
        let mut res = match fork_join(dispatch, ts) {
            Ok(o) => o,
            Err(_) => { return None; },
        };
        while res.len() > 0
            invariant
                *pr == **pl,
                hplan_wf(**pl),
                pl.av@ == view_aggs(aggs@),
                (**ids)@ == iv,
                n < 0x8000_0000,
                sizes@.len() == np,
                cap <= n,
                ne == pl.ev@.len(),
                na == pl.na,
                p0 < p1 <= np,
                forall|i: int| 0 <= i < pool@.len() ==> hbuf_ok(#[trigger] pool@[i], cap as int, ne as int, na as int, nk as int),
                tsg.len() == p1 - p0,
                res@.len() <= tsg.len(),
                forall|i: int| 0 <= i < res@.len() ==> tsg[i].post(#[trigger] res@[i]),
                forall|i: int| 0 <= i < tsg.len() ==> (#[trigger] tsg[i]).p == p0 + i
                    && *tsg[i].plan == **pl && (*tsg[i].ids)@ == iv && tsg[i].n == n && tsg[i].np == np
                    && tsg[i].sh == sh && tsg[i].cap == cap && tsg[i].m == sizes@[p0 + i],
                tot == pi.len(),
                tot <= n,
                forall|y: int| #[trigger] dfn(y) ==> (0 <= y < p0 || p0 + res@.len() <= y < p1),
                asm_ok(**pl, iv, n as int, sh, pi, gst, gp, pos@, acols@, dfn),
                wk ==> asm_kc(**pl, iv, pos@, kcols@),
                kcols@.len() == nk,
                nk == pl.keys@.len(),
            decreases res@.len(),
        {
            let ghost res0 = res@;
            let x = match res.pop() {
                Some(x) => x,
                None => { return None; },
            };
            let i = res.len();
            proof {
                assert(x == res0[i as int]);
                assert(tsg[i as int].post(x));
                assert forall|i2: int| 0 <= i2 < res@.len() implies tsg[i2].post(#[trigger] res@[i2]) by {
                    assert(res@[i2] == res0[i2]);
                }
            }
            if !x.ok {
                return None;
            }
            let p = p0 + i;
            let m = sizes[p];
            if m > n - tot {
                return None;
            }
            let ghost d1 = dfn;
            let ghost d2 = |y: int| d1(y) || y == p as int;
            proof {
                assert(tsg[i as int].p == p);
                assert(!d1(p as int));
            }
            let gs = match hg_append(pr, aggs, &x, m, &mut pos, &mut acols, &mut kcols, wk, Ghost(iv), Ghost(n as int), Ghost(p as int),
                Ghost(sh), Ghost(pi), Ghost(gst), Ghost(gp), Ghost(d1), Ghost(d2)) {
                Some(g) => g,
                None => { return None; },
            };
            proof {
                pi = gs@.0;
                gst = gs@.1;
                gp = gs@.2;
                dfn = d2;
            }
            tot = tot + m;
            let ghost pool0 = pool@;
            pool.push(x.buf);
            proof {
                assert forall|i2: int| 0 <= i2 < pool@.len() implies hbuf_ok(#[trigger] pool@[i2], cap as int, ne as int, na as int, nk as int) by {
                    if i2 < pool0.len() {
                        assert(pool@[i2] == pool0[i2]);
                    }
                }
            }
        }
        p0 = p1;
    }
    if tot != n {
        return None;
    }
    Some(HAsm { pos, acols, kcols, pi: Ghost(pi), gst: Ghost(gst), gp: Ghost(gp), done: Ghost(dfn) })
}

/// Pass 2 without a distinct argument through one hash table per partition (`hash_table_partition_pass`), in rounds
/// of one task per partition, the groups appended partition by partition (`None`: a task failed, or the partitions do
/// not hold the list's `n` tuples).
#[verifier::spinoff_prover]
fn hg_pass3(pl: &Arc<HPlan>, ids: &Arc<Vec<Vec<u32>>>, oa: &Arc<Vec<HChunk>>, aggs: &Vec<EAgg>, n: usize, np: usize,
    sh: u32, sizes: &Vec<usize>, cap: usize, workers: usize, wk: bool, dispatch: &mut Dispatch) -> (r: Option<HAsm>)
    requires
        !pl.hasx,
        hplan_wf(**pl),
        pl.av@ == view_aggs(aggs@),
        ids_len_ok((**ids)@, n as int),
        n < 0x8000_0000,
        outs_ok(**pl, (**ids)@, n as int, np as int, sh, (**oa)@),
        1 <= np <= 0x1000,
        sizes@.len() == np,
        cap <= n,
        forall|p: int| 0 <= p < np ==> #[trigger] sizes@[p] <= cap,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(h) ==> h.pi@.len() == n
            && asm_ok(**pl, (**ids)@, n as int, sh, h.pi@, h.gst@, h.gp@, h.pos@, h.acols@, h.done@)
            && (wk ==> asm_kc(**pl, (**ids)@, h.pos@, h.kcols@)),
{
    let ghost iv = (**ids)@;
    let pr: &HPlan = &**pl;
    let ne = pr.ev.len();
    let na = pr.na;
    let nk = pr.keys.len();
    proof {
        assert(*pr == **pl);
        assert(ne <= 0x100);
        assert(na <= 0x100);
    }
    if !crate::agent::support::checked_arithmetic::mul_fits(ne, cap) || !crate::agent::support::checked_arithmetic::mul_fits(na, cap)
        || !crate::agent::support::checked_arithmetic::mul_fits(3 * nk, cap) || cap >= 0x1000_0000 {
        return None;
    }
    let mut tsz: usize = 0x400;
    while tsz < 2 * cap
        invariant 0x400 <= tsz <= 0x4000_0000, cap < 0x1000_0000,
        decreases 0x4000_0000 - tsz,
    {
        tsz = tsz * 2;
    }
    proof {
        assert((2 * nk) * cap <= (3 * nk) * cap) by (nonlinear_arith) requires 0 <= nk, 0 <= cap;
    }
    let nw = if np < workers { np } else { workers };
    let mut pool: Vec<HBuf> = Vec::new();
    let mut w: usize = 0;
    while w < nw
        invariant
            w <= nw,
            ne * cap <= usize::MAX,
            na * cap <= usize::MAX,
            nk < 0x100,
            (3 * nk) * cap <= usize::MAX,
            (2 * nk) * cap <= usize::MAX,
            0x400 <= tsz <= 0x4000_0000,
            forall|i: int| 0 <= i < pool@.len() ==> hbuf3_ok(#[trigger] pool@[i], cap as int, tsz as int, na as int, nk as int),
        decreases nw - w,
    {
        let b = hbuf3_new(cap, tsz, na, nk);
        let ghost pool0 = pool@;
        pool.push(b);
        proof {
            assert forall|i: int| 0 <= i < pool@.len() implies hbuf3_ok(#[trigger] pool@[i], cap as int, tsz as int, na as int, nk as int) by {
                if i < pool0.len() {
                    assert(pool@[i] == pool0[i]);
                }
            }
        }
        w = w + 1;
    }
    // Room for the groups up front (no regrowth copies; untouched capacity costs no memory).
    let gres: usize = if n < GRES { n } else { GRES };
    let mut pos: Vec<usize> = Vec::with_capacity(gres);
    let mut acols: Vec<Vec<SVal<'static>>> = Vec::new();
    let mut j0: usize = 0;
    while j0 < na
        invariant j0 <= na, acols@.len() == j0, forall|j: int| 0 <= j < j0 ==> (#[trigger] acols@[j])@.len() == 0,
        decreases na - j0,
    {
        let ghost ac0 = acols@;
        acols.push(Vec::with_capacity(gres));
        proof {
            assert forall|j: int| 0 <= j < j0 + 1 implies (#[trigger] acols@[j])@.len() == 0 by {
                if j < j0 {
                    assert(acols@[j] == ac0[j]);
                }
            }
        }
        j0 = j0 + 1;
    }
    let mut kcols: Vec<Vec<SVal<'static>>> = Vec::new();
    let mut k0: usize = 0;
    while k0 < nk
        invariant k0 <= nk, kcols@.len() == k0, forall|k: int| 0 <= k < k0 ==> (#[trigger] kcols@[k])@.len() == 0,
        decreases nk - k0,
    {
        let ghost kc0 = kcols@;
        kcols.push(if wk { Vec::with_capacity(gres) } else { Vec::new() });
        proof {
            assert forall|k: int| 0 <= k < k0 + 1 implies (#[trigger] kcols@[k])@.len() == 0 by {
                if k < k0 {
                    assert(kcols@[k] == kc0[k]);
                }
            }
        }
        k0 = k0 + 1;
    }
    let ghost mut pi: Seq<int> = Seq::empty();
    let ghost mut gst: Seq<int> = seq![0int];
    let ghost mut gp: Seq<int> = Seq::empty();
    let ghost mut dfn: spec_fn(int) -> bool = |y: int| false;
    proof {
        reveal(asm_pi);
        reveal(asm_gst);
        reveal(asm_keys);
        reveal(asm_vals);
        assert(asm_ok(**pl, iv, n as int, sh, pi, gst, gp, pos@, acols@, dfn));
        reveal(asm_kc);
        assert(asm_kc(**pl, iv, pos@, kcols@));
    }
    let mut tot: usize = 0;
    let mut p0: usize = 0;
    while p0 < np
        invariant
            *pr == **pl,
            hplan_wf(**pl),
            pl.av@ == view_aggs(aggs@),
            ids_len_ok(iv, n as int),
            (**ids)@ == iv,
            n < 0x8000_0000,
            outs_ok(**pl, iv, n as int, np as int, sh, (**oa)@),
            1 <= np <= 0x1000,
            sizes@.len() == np,
            cap <= n,
            forall|p: int| 0 <= p < np ==> #[trigger] sizes@[p] <= cap,
            1 <= nw <= MAX_WORKERS,
            ne == pl.ev@.len(),
            na == pl.na,
            !pl.hasx, cap < 0x1000_0000, 0x400 <= tsz <= 0x4000_0000,
            forall|i: int| 0 <= i < pool@.len() ==> hbuf3_ok(#[trigger] pool@[i], cap as int, tsz as int, na as int, nk as int),
            p0 <= np,
            tot == pi.len(),
            tot <= n,
            forall|y: int| #[trigger] dfn(y) ==> 0 <= y < p0,
            asm_ok(**pl, iv, n as int, sh, pi, gst, gp, pos@, acols@, dfn),
            wk ==> asm_kc(**pl, iv, pos@, kcols@),
            kcols@.len() == nk,
            nk == pl.keys@.len(),
        decreases np - p0,
    {
        let p1 = if np - p0 > nw { p0 + nw } else { np };
        let mut ts: Vec<HTask3> = Vec::new();
        let mut p = p0;
        while p < p1
            invariant
                hplan_wf(**pl),
                ids_len_ok(iv, n as int),
                (**ids)@ == iv,
                n < 0x8000_0000,
                outs_ok(**pl, iv, n as int, np as int, sh, (**oa)@),
                sizes@.len() == np,
                cap <= n,
                forall|p2: int| 0 <= p2 < np ==> #[trigger] sizes@[p2] <= cap,
                ne == pl.ev@.len(),
                na == pl.na,
            !pl.hasx, cap < 0x1000_0000, 0x400 <= tsz <= 0x4000_0000,
                forall|i: int| 0 <= i < pool@.len() ==> hbuf3_ok(#[trigger] pool@[i], cap as int, tsz as int, na as int, nk as int),
                p0 <= p <= p1 <= np,
                nk == pl.keys@.len(),
                ts@.len() == p - p0,
                forall|i: int| 0 <= i < ts@.len() ==> (#[trigger] ts@[i]).pre() && ts@[i].p == p0 + i
                    && *ts@[i].plan == **pl && (*ts@[i].ids)@ == iv && ts@[i].n == n && ts@[i].np == np
                    && ts@[i].sh == sh && ts@[i].cap == cap && ts@[i].tsz == tsz && ts@[i].m == sizes@[p0 + i],
            decreases p1 - p,
        {
            let ghost pool0 = pool@;
            let buf = match pool.pop() {
                Some(b) => b,
                None => { return None; },
            };
            proof {
                assert(buf == pool0[pool0.len() - 1]);
                assert forall|i: int| 0 <= i < pool@.len() implies hbuf3_ok(#[trigger] pool@[i], cap as int, tsz as int, na as int, nk as int) by {
                    assert(pool@[i] == pool0[i]);
                }
            }
            let task = HTask3 { plan: pl.clone(), ids: ids.clone(), outs: oa.clone(), n, p, m: sizes[p], np, sh, cap, tsz, buf };
            let ghost ts0 = ts@;
            ts.push(task);
            proof {
                assert forall|i: int| 0 <= i < ts@.len() implies (#[trigger] ts@[i]).pre() && ts@[i].p == p0 + i
                    && *ts@[i].plan == **pl && (*ts@[i].ids)@ == iv && ts@[i].n == n && ts@[i].np == np
                    && ts@[i].sh == sh && ts@[i].cap == cap && ts@[i].tsz == tsz && ts@[i].m == sizes@[p0 + i] by {
                    if i < ts0.len() {
                        assert(ts@[i] == ts0[i]);
                    }
                }
            }
            p = p + 1;
        }
        let ghost tsg = ts@;
        let mut res = match fork_join(dispatch, ts) {
            Ok(o) => o,
            Err(_) => { return None; },
        };
        while res.len() > 0
            invariant
                *pr == **pl,
                hplan_wf(**pl),
                pl.av@ == view_aggs(aggs@),
                (**ids)@ == iv,
                n < 0x8000_0000,
                sizes@.len() == np,
                cap <= n,
                ne == pl.ev@.len(),
                na == pl.na,
            !pl.hasx, cap < 0x1000_0000, 0x400 <= tsz <= 0x4000_0000,
                p0 < p1 <= np,
                forall|i: int| 0 <= i < pool@.len() ==> hbuf3_ok(#[trigger] pool@[i], cap as int, tsz as int, na as int, nk as int),
                tsg.len() == p1 - p0,
                res@.len() <= tsg.len(),
                forall|i: int| 0 <= i < res@.len() ==> tsg[i].post(#[trigger] res@[i]),
                forall|i: int| 0 <= i < tsg.len() ==> (#[trigger] tsg[i]).p == p0 + i
                    && *tsg[i].plan == **pl && (*tsg[i].ids)@ == iv && tsg[i].n == n && tsg[i].np == np
                    && tsg[i].sh == sh && tsg[i].cap == cap && tsg[i].tsz == tsz && tsg[i].m == sizes@[p0 + i],
                tot == pi.len(),
                tot <= n,
                forall|y: int| #[trigger] dfn(y) ==> (0 <= y < p0 || p0 + res@.len() <= y < p1),
                asm_ok(**pl, iv, n as int, sh, pi, gst, gp, pos@, acols@, dfn),
                wk ==> asm_kc(**pl, iv, pos@, kcols@),
                kcols@.len() == nk,
                nk == pl.keys@.len(),
            decreases res@.len(),
        {
            let ghost res0 = res@;
            let x = match res.pop() {
                Some(x) => x,
                None => { return None; },
            };
            let i = res.len();
            proof {
                assert(x == res0[i as int]);
                assert(tsg[i as int].post(x));
                assert forall|i2: int| 0 <= i2 < res@.len() implies tsg[i2].post(#[trigger] res@[i2]) by {
                    assert(res@[i2] == res0[i2]);
                }
            }
            if !x.ok {
                return None;
            }
            let p = p0 + i;
            let m = sizes[p];
            if m > n - tot {
                return None;
            }
            let ghost d1 = dfn;
            let ghost d2 = |y: int| d1(y) || y == p as int;
            proof {
                assert(tsg[i as int].p == p);
                assert(!d1(p as int));
            }
            let gs = match hg_append(pr, aggs, &x, m, &mut pos, &mut acols, &mut kcols, wk, Ghost(iv), Ghost(n as int), Ghost(p as int),
                Ghost(sh), Ghost(pi), Ghost(gst), Ghost(gp), Ghost(d1), Ghost(d2)) {
                Some(g) => g,
                None => { return None; },
            };
            proof {
                pi = gs@.0;
                gst = gs@.1;
                gp = gs@.2;
                dfn = d2;
            }
            tot = tot + m;
            let ghost pool0 = pool@;
            pool.push(x.buf);
            proof {
                assert forall|i2: int| 0 <= i2 < pool@.len() implies hbuf3_ok(#[trigger] pool@[i2], cap as int, tsz as int, na as int, nk as int) by {
                    if i2 < pool0.len() {
                        assert(pool@[i2] == pool0[i2]);
                    }
                }
            }
        }
        p0 = p1;
    }
    if tot != n {
        return None;
    }
    Some(HAsm { pos, acols, kcols, pi: Ghost(pi), gst: Ghost(gst), gp: Ghost(gp), done: Ghost(dfn) })
}

/// The output relation: per group the key row of its representative and its aggregate values (the columns moved).
#[verifier::spinoff_prover]
fn hg_rel<'a>(pl: &HPlan, h: HAsm, Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(n): Ghost<int>, Ghost(sh): Ghost<u32>)
    -> (r: Option<MRel<'a>>)
    requires
        hplan_wf(*pl),
        n < 0x8000_0000,
        h.pi@.len() == n,
        asm_ok(*pl, iv, n, sh, h.pi@, h.gst@, h.gp@, h.pos@, h.acols@, h.done@),
        asm_kc(*pl, iv, h.pos@, h.kcols@),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == pl.keys@.len() + pl.na && m.len == h.pos@.len()
            && forall|o: int| 0 <= o < h.pos@.len() ==> #[trigger] mrel_rows(&m)[o]
                == hkrow(pl.keys@, ids_tuple(iv, h.pos@[o] as int)) + arow(h.acols@, pl.na as int, o),
{
    let ghost hg = h;
    let nk = pl.keys.len();
    let na = pl.na;
    let HAsm { pos, acols, kcols, pi: _, gst: _, gp: _, done: _ } = h;
    let total = pos.len();
    if total >= 0xffff_ffff {
        return None;
    }
    proof {
        reveal(asm_vals);
        reveal(asm_kc);
    }
    let mut cols: Vec<Vec<SVal<'a>>> = kcols;
    let mut ac: Vec<Vec<SVal<'a>>> = acols;
    let ghost kc0 = cols@;
    let ghost ac0 = ac@;
    cols.append(&mut ac);
    let m = MRel { width: nk + na, len: total, cols };
    proof {
        assert(m.cols@ == kc0 + ac0);
        assert forall|c: int| 0 <= c < m.width implies (#[trigger] m.cols@[c])@.len() == m.len by {
            if c < nk {
                assert(m.cols@[c] == hg.kcols@[c]);
            } else {
                assert(m.cols@[c] == hg.acols@[c - nk]);
            }
        }
        assert forall|c: int, i: int| 0 <= c < m.width && 0 <= i < m.len implies sval_ok(#[trigger] m.cols@[c]@[i]) by {
            if c < nk {
                assert(m.cols@[c] == hg.kcols@[c]);
            } else {
                assert(m.cols@[c] == hg.acols@[c - nk]);
                assert(gval_ok(*pl, iv, hg.pi@, hg.gst@[i], hg.gst@[i + 1], c - nk, hg.acols@[c - nk]@[i]));
            }
        }
        assert(mrel_wf(&m));
        assert forall|o: int| 0 <= o < total implies #[trigger] mrel_rows(&m)[o]
            == hkrow(pl.keys@, ids_tuple(iv, hg.pos@[o] as int)) + arow(hg.acols@, pl.na as int, o) by {
            let e = hkrow(pl.keys@, ids_tuple(iv, hg.pos@[o] as int)) + arow(hg.acols@, pl.na as int, o);
            assert forall|c: int| 0 <= c < m.width implies #[trigger] mrel_row(&m, o)[c] == e[c] by {
                if c < nk {
                    assert(m.cols@[c] == hg.kcols@[c]);
                    assert(m.cols@[c]@[o]@ == hval(pl.keys@[c], ids_tuple(iv, hg.pos@[o] as int)));
                } else {
                    assert(m.cols@[c] == hg.acols@[c - nk]);
                }
            }
            assert(mrel_row(&m, o) =~= e);
        }
    }
    Some(m)
}

#[verifier::spinoff_prover]
proof fn lemma_link_in<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, pl: HPlan, kv: Seq<Expr>, av: Seq<Agg>, pi: Seq<int>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        hplan_wf(pl),
        plan_env(db, env, pl, kv, av),
        pi.len() == rs.n,
        forall|y: int| 0 <= y < pi.len() ==> 0 <= #[trigger] pi[y] < rs.n && tgood(pl, ids_tuple(rs.ids@, pi[y])),
    ensures
        forall|q: int| 0 <= q < rs.n ==> #[trigger] group_input(db, svals_view(env.ctx@) + prows(db, env.inputs@, rs, pi)[q], kv, av)
            == Ok::<(Row, Row), SqlError>((hkrow(pl.keys@, ids_tuple(rs.ids@, pi[q])), targs(pl, ids_tuple(rs.ids@, pi[q])))),
{
    let iv = rs.ids@;
    let c = svals_view(env.ctx@);
    let rows = prows(db, env.inputs@, rs, pi);
    assert forall|q: int| 0 <= q < rs.n implies #[trigger] group_input(db, c + rows[q], kv, av)
        == Ok::<(Row, Row), SqlError>((hkrow(pl.keys@, ids_tuple(iv, pi[q])), targs(pl, ids_tuple(iv, pi[q])))) by {
        let t = ids_tuple(iv, pi[q]);
        assert(src_tuple(rs, pi[q]) =~= t);
        lemma_env_row_src(db, env, rs, pi[q]);
        assert(tuple_ok(db, env.inputs@, src_tuple(rs, pi[q])));
        assert(rows[q] == src_rows(db, env.inputs@, rs)[pi[q]]);
        lemma_row_sem(db, env, pl, kv, av, t);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_link_group(pl: HPlan, iv: Seq<Vec<u32>>, pi: Seq<int>, gst: Seq<int>, G: int, n: int, ks: Seq<Row>,
    args: Seq<Row>, tags: Seq<(u8, u32)>, outkeys: Seq<Row>, acols: Seq<Vec<SVal<'static>>>, o: int)
    requires
        hplan_wf(pl),
        ks.len() == n,
        args.len() == n,
        forall|q: int| 0 <= q < n ==> #[trigger] args[q] == targs(pl, ids_tuple(iv, pi[q])),
        rows_tagged(ks, n, tags),
        tags.len() == pl.keys@.len(),
        gst.len() == G + 1,
        gst[0] == 0,
        gst[G] == n,
        forall|z: int| 0 <= z < G ==> #[trigger] gst[z] < gst[z + 1],
        outkeys.len() == G,
        forall|o1: int, o2: int| 0 <= o1 < G && 0 <= o2 < G && o1 != o2 ==> outkeys[o1] != outkeys[o2],
        forall|o1: int, y: int| #![trigger ks[y], outkeys[o1]] 0 <= o1 < G && gst[o1] <= y < gst[o1 + 1] ==> ks[y] == outkeys[o1],
        forall|j: int, o1: int| 0 <= j < pl.na && 0 <= o1 < G ==> #[trigger] gval_ok(pl, iv, pi, gst[o1], gst[o1 + 1], j, acols[j]@[o1]),
        0 <= o < G,
    ensures
        agg_row(pl.av@, group_members(ks, args, outkeys[o])) == Ok::<Row, SqlError>(arow(acols, pl.na as int, o)),
        aggs_order_free(pl.av@, group_members(ks, args, outkeys[o])),
{
    let av = pl.av@;
    let na = pl.na as int;
    lemma_starts(gst, G, o);
    lemma_starts_le(gst, G, o + 1);
    let a = gst[o];
    let b = gst[o + 1];
    let k = outkeys[o];
    assert(0 <= a < b <= n);
    assert(ks[a] == k);
    lemma_rows_tagged_exact(ks, n, tags);
    assert forall|q: int| 0 <= q < ks.len() implies #[trigger] row_not_distinct(ks[q], k) == (a <= q < b) by {
        lemma_rows_nd(ks[q], ks[a], tags);
        let o2 = lemma_run_from(gst, G, q, 0);
        assert(ks[q] == outkeys[o2]);
        if o2 < o {
            lemma_starts_mono(gst, G, o2 + 1, o);
            assert(outkeys[o2] != outkeys[o]);
        } else if o2 > o {
            lemma_starts_mono(gst, G, o + 1, o2);
            assert(outkeys[o2] != outkeys[o]);
        }
    }
    lemma_members_run(ks, args, k, a, b, n);
    assert(ks.take(n) =~= ks);
    assert(args.take(n) =~= args);
    let mg = group_members(ks, args, k);
    assert(mg == args.subrange(a, b));
    assert forall|j: int| 0 <= j < na implies #[trigger] column(mg, j) == gvals(pl, iv, pi, j, a, b) by {
        assert forall|r: int| 0 <= r < b - a implies #[trigger] column(mg, j)[r] == gvals(pl, iv, pi, j, a, b)[r] by {
            assert(mg[r] == args[a + r]);
        }
        assert(column(mg, j) =~= gvals(pl, iv, pi, j, a, b));
    }
    let vr = Seq::new(av.len(), |j: int| agg_value(av[j], column(mg, j)));
    let ar = arow(acols, na, o);
    assert forall|j: int| 0 <= j < vr.len() implies #[trigger] vr[j] == Ok::<Val, SqlError>(ar[j]) by {
        assert(gval_ok(pl, iv, pi, a, b, j, acols[j]@[o]));
    }
    lemma_collect_all(vr, ar);
    assert forall|j: int| 0 <= j < av.len() implies #[trigger] agg_order_free(av[j], column(mg, j)) by {
        assert(gval_ok(pl, iv, pi, a, b, j, acols[j]@[o]));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_hg_link<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, input: Query, pl: HPlan, kv: Seq<Expr>,
    av: Seq<Agg>, sh: u32, pi: Seq<int>, gst: Seq<int>, gp: Seq<int>, pos: Seq<usize>, acols: Seq<Vec<SVal<'static>>>,
    done: spec_fn(int) -> bool, mrows: Seq<Row>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, rs)),
        hplan_wf(pl),
        plan_env(db, env, pl, kv, av),
        asm_ok(pl, rs.ids@, rs.n as int, sh, pi, gst, gp, pos, acols, done),
        pi.len() == rs.n,
        mrows.len() == pos.len(),
        forall|o: int| 0 <= o < pos.len() ==> #[trigger] mrows[o]
            == hkrow(pl.keys@, ids_tuple(rs.ids@, pos[o] as int)) + arow(acols, pl.na as int, o),
    ensures
        bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, mrows),
{
    reveal(asm_pi);
    reveal(asm_gst);
    reveal(asm_keys);
    reveal(asm_vals);
    let iv = rs.ids@;
    let n = rs.n as int;
    let c = svals_view(env.ctx@);
    let G = pos.len() as int;
    let na = pl.na as int;
    assert(perm_n(pi, n));
    lemma_prows(db, env.inputs@, rs, pi, c, input);
    let rows = prows(db, env.inputs@, rs, pi);
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    let tags = Seq::new(kv.len(), |p: int| tcol_tag(pl.keys@[p].col));
    lemma_link_in(db, env, rs, pl, kv, av, pi);
    assert forall|q: int| 0 <= q < n implies #[trigger] ks[q] == hkrow(pl.keys@, ids_tuple(iv, pi[q])) by {
        assert(group_input(db, c + rows[q], kv, av)
            == Ok::<(Row, Row), SqlError>((hkrow(pl.keys@, ids_tuple(iv, pi[q])), targs(pl, ids_tuple(iv, pi[q])))));
    }
    assert forall|q: int| 0 <= q < n implies #[trigger] args[q] == targs(pl, ids_tuple(iv, pi[q])) by {
        assert(group_input(db, c + rows[q], kv, av)
            == Ok::<(Row, Row), SqlError>((hkrow(pl.keys@, ids_tuple(iv, pi[q])), targs(pl, ids_tuple(iv, pi[q])))));
    }
    assert(rows_tagged(ks, n, tags)) by {
        assert forall|q: int, p: int| 0 <= q < n && 0 <= p < tags.len() implies has_tag(#[trigger] ks[q][p], tags[p]) by {
            let t = ids_tuple(iv, pi[q]);
            assert(ks[q] == hkrow(pl.keys@, t));
            lemma_tcol_tag(pl.keys@[p].col, t[pl.keys@[p].k as int] as int);
        }
        assert forall|q: int| 0 <= q < n implies (#[trigger] ks[q]).len() == tags.len() by {
            assert(ks[q] == hkrow(pl.keys@, ids_tuple(iv, pi[q])));
        }
    }
    let outkeys = Seq::new(G as nat, |o: int| hkrow(pl.keys@, ids_tuple(iv, pos[o] as int)));
    let aggrows = Seq::new(G as nat, |o: int| arow(acols, na, o));
    assert forall|o: int| 0 <= o < G implies 0 <= #[trigger] gst[o] < n && outkeys[o] == ks[gst[o]] by {
        lemma_starts(gst, G, o);
        assert(pos[o] as int == pi[gst[o]]);
    }
    assert forall|o1: int, y: int| #![trigger ks[y], outkeys[o1]] 0 <= o1 < G && gst[o1] <= y < gst[o1 + 1] implies ks[y] == outkeys[o1] by {
        lemma_starts(gst, G, o1);
        lemma_starts_le(gst, G, o1 + 1);
        assert(hkrow(pl.keys@, ids_tuple(iv, pi[y])) == hkrow(pl.keys@, ids_tuple(iv, pos[o1] as int)));
    }
    assert(outkeys.no_duplicates()) by {
        assert forall|o1: int, o2: int| 0 <= o1 < G && 0 <= o2 < G && o1 != o2 implies outkeys[o1] != outkeys[o2] by {}
    }
    assert forall|o: int| 0 <= o < G implies ks.contains(#[trigger] outkeys[o]) by {
        assert(ks[gst[o]] == outkeys[o]);
    }
    assert forall|q: int| 0 <= q < n implies outkeys.contains(#[trigger] ks[q]) by {
        if G == 0 {
            assert(gst[0] == n);
        }
        let o = lemma_run_from(gst, G, q, 0);
        assert(ks[q] == outkeys[o]);
    }
    assert(pl.av@ == av);
    assert forall|o: int| 0 <= o < G implies #[trigger] agg_row(av, group_members(ks, args, outkeys[o])) == Ok::<Row, SqlError>(aggrows[o]) by {
        lemma_link_group(pl, iv, pi, gst, G, n, ks, args, tags, outkeys, acols, o);
    }
    assert forall|o: int| 0 <= o < G implies #[trigger] aggs_order_free(av, group_members(ks, args, outkeys[o])) by {
        lemma_link_group(pl, iv, pi, gst, G, n, ks, args, tags, outkeys, acols, o);
    }
    assert forall|q: int| 0 <= q < rows.len() implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok by {}
    assert forall|o: int| 0 <= o < G implies #[trigger] mrows[o] == outkeys[o] + aggrows[o] by {}
    lemma_group_link(db, c, rows, input, kv, av, tags, outkeys, aggrows, mrows);
}

/// A copy of the list (when this path gives it back).
fn hg_back<'a>(ids: &Vec<Vec<u32>>, n: usize, Ghost(db): Ghost<Database>, Ghost(inputs): Ghost<Seq<Input<'a>>>,
    Ghost(rs): Ghost<RowSet>) -> (r: RowSet)
    requires rowset_wf(db, inputs, &rs), rs.n == n, ids@ == rs.ids@,
    ensures rowset_wf(db, inputs, &r), src_rows(db, inputs, &r) == src_rows(db, inputs, &rs),
{
    let r = RowSet { n, ids: crate::agent::relations::tuple_lists::copy_id_lists(ids) };
    proof {
        assert forall|q: int| 0 <= q < n implies #[trigger] src_tuple(&r, q) == src_tuple(&rs, q) by {
            assert(src_tuple(&r, q) =~= src_tuple(&rs, q));
        }
        assert forall|k: int| 0 <= k < inputs.len() implies (#[trigger] r.ids@[k])@.len() == r.n by {
            assert(r.ids@[k]@ == rs.ids@[k]@);
        }
        assert(src_rows(db, inputs, &r) =~= src_rows(db, inputs, &rs));
    }
    r
}

/// The partitions of the few-groups path (`few_groups_aggregation`): about a quarter of the workers, at least 2 (its pass 2
/// merges few groups per partition; every task more is one more thread started on the calling thread).
fn few_parts(workers: usize) -> (r: (usize, u32))
    ensures 1 <= r.0 <= 0x1000, r.1 < 64,
{
    let mut b: u32 = 1;
    let mut np: usize = 2;
    while b < 12 && np * 4 < workers
        invariant 1 <= b <= 12, 2 <= np <= 0x1000,
        decreases 12 - b,
    {
        b = b + 1;
        np = if np <= 0x800 { np * 2 } else { 0x1000 };
    }
    (np, 64 - b)
}

/// `GROUP BY keys` with `aggs` over the tuple list on up to `workers` threads, when some aggregate is a
/// COUNT(DISTINCT) of an exact stored column and the keys are stored columns (`Err`: not this path, the list back).
/// The groups come as a relation (`GOut::Rel`), also with `top`.
pub fn hgroup_out<'a, 'b>(env: &Env<'a, 'b>, rs: RowSet, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, workers: usize, top: bool,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Result<GOut<'a>, RowSet>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(GOut::Rel(m)) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
        r matches Ok(GOut::Top(g)) ==> top && gtop_ok(db, env, view_exprs(keys@), view_aggs(aggs@), &g)
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, gtop_rows(db, &g)),
        r matches Err(r2) ==> rowset_wf(db, env.inputs@, &r2)
            && bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &r2)),
{
    let n = rs.n;
    if n < HMIN || n >= 0x8000_0000 {
        return Err(rs);
    }
    let pl = match hg_plan(env, keys, aggs, Ghost(db)) {
        Some(p) => p,
        None => { return Err(rs); },
    };
    let ghost rsg = rs;
    let ghost inputs = env.inputs@;
    let mut b: u32 = 1;
    let mut np: usize = 2;
    while b < 12 && (np < workers || n / np > HPART)
        invariant 1 <= b <= 12, 2 <= np <= 0x1000,
        decreases 12 - b,
    {
        b = b + 1;
        np = if np <= 0x800 { np * 2 } else { 0x1000 };
    }
    let sh: u32 = 64 - b;
    proof {
        crate::exec::ast::lemma_view_aggs_index(aggs@);
        assert(rs.ids@.len() == pl.nin);
        assert(ids_len_ok(rs.ids@, n as int));
    }
    let RowSet { n: _, ids } = rs;
    let ida = Arc::new(ids);
    let ghost plv = pl;
    let pla = Arc::new(pl);
    proof {
        assert((*ida)@ == rsg.ids@);
        assert(*pla == plv);
    }
    // the few-groups path: about a quarter as many partitions as workers (its pass 2 merges few groups)
    let (np2, sh2) = few_parts(workers);
    let few = if !pla.hasx { crate::agent::aggregation::hash::few_groups_aggregation::hg_few(&pla, &ida, aggs, n, np2, sh2, workers, true, dispatch) } else { None };
    let ghost mut shu: u32 = sh;
    let h = match few {
        Some(h) => {
            proof { shu = sh2; }
            h
        },
        None => {
            let outs = match hg_pass1(&pla, &ida, n, np, sh, workers, dispatch) {
                Some(o) => o,
                None => { return Err(hg_back(&*ida, n, Ghost(db), Ghost(inputs), Ghost(rsg))); },
            };
            let (sizes, cap) = match hg_sizes(&outs, np, n) {
                Some(s) => s,
                None => { return Err(hg_back(&*ida, n, Ghost(db), Ghost(inputs), Ghost(rsg))); },
            };
            let oa = Arc::new(outs);
            let h0 = if !pla.hasx { hg_pass3(&pla, &ida, &oa, aggs, n, np, sh, &sizes, cap, workers, true, dispatch) } else {
                hg_pass2(&pla, &ida, &oa, aggs, n, np, sh, &sizes, cap, workers, true, dispatch) };
            match h0 {
                Some(h) => h,
                None => { return Err(hg_back(&*ida, n, Ghost(db), Ghost(inputs), Ghost(rsg))); },
            }
        },
    };
    let ghost hg = h;
    let m = match hg_rel(&*pla, h, Ghost(rsg.ids@), Ghost(n as int), Ghost(shu)) {
        Some(m) => m,
        None => { return Err(hg_back(&*ida, n, Ghost(db), Ghost(inputs), Ghost(rsg))); },
    };
    proof {
        assert(plv.keys@.len() == keys@.len());
        lemma_hg_link(db, env, &rsg, input, plv, view_exprs(keys@), view_aggs(aggs@), shu, hg.pi@, hg.gst@, hg.gp@, hg.pos@,
            hg.acols@, hg.done@, mrel_rows(&m));
    }
    Ok(GOut::Rel(m))
}

/// `hgroup_out` for a top-k caller: the groups with their aggregate values and their representative tuples, the key
/// columns not built (`hash_group_top_k`; the caller reads the keys of the groups it outputs). `Err`: not this path, the list
/// back.
pub fn hgroup_top<'a, 'b>(env: &Env<'a, 'b>, rs: RowSet, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Result<HTop, RowSet>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(h) ==> htop_ok(&h, keys@.len() as int, aggs@.len() as int)
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, htop_rows(&h)),
        r matches Err(r2) ==> rowset_wf(db, env.inputs@, &r2)
            && bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &r2)),
{
    let n = rs.n;
    if n < HMIN || n >= 0x8000_0000 {
        return Err(rs);
    }
    let pl = match hg_plan(env, keys, aggs, Ghost(db)) {
        Some(p) => p,
        None => { return Err(rs); },
    };
    let ghost rsg = rs;
    let ghost inputs = env.inputs@;
    let mut b: u32 = 1;
    let mut np: usize = 2;
    while b < 12 && (np < workers || n / np > HPART)
        invariant 1 <= b <= 12, 2 <= np <= 0x1000,
        decreases 12 - b,
    {
        b = b + 1;
        np = if np <= 0x800 { np * 2 } else { 0x1000 };
    }
    let sh: u32 = 64 - b;
    proof {
        crate::exec::ast::lemma_view_aggs_index(aggs@);
        assert(rs.ids@.len() == pl.nin);
        assert(ids_len_ok(rs.ids@, n as int));
    }
    let RowSet { n: _, ids } = rs;
    let ida = Arc::new(ids);
    let ghost plv = pl;
    let pla = Arc::new(pl);
    proof {
        assert((*ida)@ == rsg.ids@);
        assert(*pla == plv);
    }
    // the few-groups path: about a quarter as many partitions as workers (its pass 2 merges few groups)
    let (np2, sh2) = few_parts(workers);
    let few = if !pla.hasx { crate::agent::aggregation::hash::few_groups_aggregation::hg_few(&pla, &ida, aggs, n, np2, sh2, workers, false, dispatch) } else { None };
    let ghost mut shu: u32 = sh;
    let h = match few {
        Some(h) => {
            proof { shu = sh2; }
            h
        },
        None => {
            let outs = match hg_pass1(&pla, &ida, n, np, sh, workers, dispatch) {
                Some(o) => o,
                None => { return Err(hg_back(&*ida, n, Ghost(db), Ghost(inputs), Ghost(rsg))); },
            };
            let (sizes, cap) = match hg_sizes(&outs, np, n) {
                Some(s) => s,
                None => { return Err(hg_back(&*ida, n, Ghost(db), Ghost(inputs), Ghost(rsg))); },
            };
            let oa = Arc::new(outs);
            let h0 = if !pla.hasx { hg_pass3(&pla, &ida, &oa, aggs, n, np, sh, &sizes, cap, workers, false, dispatch) } else {
                hg_pass2(&pla, &ida, &oa, aggs, n, np, sh, &sizes, cap, workers, false, dispatch) };
            match h0 {
                Some(h) => h,
                None => { return Err(hg_back(&*ida, n, Ghost(db), Ghost(inputs), Ghost(rsg))); },
            }
        },
    };
    let ghost hg = h;
    if h.pos.len() >= 0x4000_0000 {
        return Err(hg_back(&*ida, n, Ghost(db), Ghost(inputs), Ghost(rsg)));
    }
    let HAsm { pos, acols, kcols: _, pi: _, gst: _, gp: _, done: _ } = h;
    let ht = HTop { pl: pla, ids: ida, n, pos, acols };
    proof {
        assert(plv.keys@.len() == keys@.len());
        assert(*ht.pl == plv);
        assert((*ht.ids)@ == rsg.ids@);
        lemma_pos_good(plv, rsg.ids@, n as int, shu, hg.pi@, hg.gst@, hg.gp@, hg.pos@, hg.acols@, hg.done@);
        reveal(asm_vals);
        assert forall|j: int, o: int| 0 <= j < plv.na && 0 <= o < ht.pos@.len() implies sval_ok(#[trigger] ht.acols@[j]@[o]) by {
            assert(gval_ok(plv, rsg.ids@, hg.pi@, hg.gst@[o], hg.gst@[o + 1], j, hg.acols@[j]@[o]));
        }
        assert(htop_ok(&ht, keys@.len() as int, aggs@.len() as int));
        let rows = htop_rows(&ht);
        assert forall|o: int| 0 <= o < hg.pos@.len() implies #[trigger] rows[o]
            == hkrow(plv.keys@, ids_tuple(rsg.ids@, hg.pos@[o] as int)) + arow(hg.acols@, plv.na as int, o) by {
            assert(rows[o] == htop_row(&ht, o));
        }
        lemma_hg_link(db, env, &rsg, input, plv, view_exprs(keys@), view_aggs(aggs@), shu, hg.pi@, hg.gst@, hg.gp@, hg.pos@,
            hg.acols@, hg.done@, rows);
    }
    Ok(ht)
}

} // verus!
