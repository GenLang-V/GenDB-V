//! List-based links for groupings over a tuple list that is never written (`eager_aggregation`): the list is a ghost
//! column-major id sequence `iv` of `n` tuples. `lemma_block_keep_l` / `lemma_flat_bag_l` are `from_block_correctness`'s
//! `lemma_block_keep` and `join_tree_flattening::eval_flat`'s link over such a list; `merged_out_l` is `dense_group_by::merged_out` over it
//! (the identity order).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::relation::*;
use crate::exec::ast::*;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::aggregation::general_group_by::{keys_of, gargs_of, ks_keys, gcol_of};
use crate::agent::aggregation::dense::dense_group_by::{
    ids_ok, rtup, Shape, KSrc, shape_wf, binds2, rgood, krow2, arow, rfull, lemma_key_sem2, anull, lemma_arg_sem2,
    alldig, CList, cl_ok, kdec2, lemma_exact_ent, mstate, merge_groups, lemma_ks_distinct, set_columns, nnlen,
    lemma_merged_keys, agg_shape, agg_bound, lemma_merged_cells, cells_all, agg_columns, lemma_out_rows,
    lemma_cells_order_free, agg_tail, lemma_group_link, ktags2
};
use crate::agent::expressions::compiled_expressions::nx_spec;
use crate::engine_link::order_free::*;
use crate::agent::joins::from_block_correctness::*;
use crate::agent::joins::join_tree_flattening::{fl_tree, fl_conjs, fl_ok, spine_inputs, lemma_spine_inputs, lemma_flat_eval};
use crate::link::join::keep;
use crate::link::query::{lemma_nodup_same_multiset, lemma_map_multiset};
use crate::engine_link::bag::{lemma_keep_bag, lemma_bag_contains};
use crate::bridge::collect::lemma_collect_all;

verus! {

/// `n` tuples of the inputs, column-major.
pub open spec fn lwf<'a>(db: Database, inputs: Seq<Input<'a>>, iv: Seq<Seq<u32>>, n: int) -> bool {
    &&& 0 <= n
    &&& iv.len() == inputs.len()
    &&& ids_ok(iv, n)
    &&& forall|q: int| 0 <= q < n ==> tuple_ok(db, inputs, #[trigger] rtup(iv, q))
}

pub open spec fn lrows<'a>(db: Database, inputs: Seq<Input<'a>>, iv: Seq<Seq<u32>>, n: int) -> Seq<Row> {
    Seq::new(n as nat, |q: int| tuple_row(db, inputs, rtup(iv, q)))
}

pub open spec fn ltups(iv: Seq<Seq<u32>>, n: int) -> Seq<Seq<u32>> {
    Seq::new(n as nat, |q: int| rtup(iv, q))
}

pub open spec fn tl_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, conjs: Seq<Pred>, t: Seq<Seq<u32>>) -> bool {
    &&& t.no_duplicates()
    &&& forall|x: Seq<u32>| #[trigger] t.contains(x) <==> full_tuple(db, env.inputs@, x) && all_true(db, env, x, conjs)
}

/// `from_block_correctness::lemma_block_keep` over a tuple list.
pub proof fn lemma_block_keep_l<'a, 'b>(db: Database, env: &Env<'a, 'b>, tree: Query, conjs: Seq<Pred>, t: Seq<Seq<u32>>)
    requires
        env_ok(env, db),
        env.inputs@.len() >= 1,
        prod_leaves(tree).len() == env.inputs@.len(),
        forall|k: int| 0 <= k < env.inputs@.len() ==> leaf_ok(db, svals_view(env.ctx@), #[trigger] prod_leaves(tree)[k], &env.inputs@[k]),
        conjs_total(db, env, conjs),
        tl_exact(db, env, conjs, t),
    ensures
        eval_query(db, svals_view(env.ctx@), tree) is Ok,
        conjs_ok_on(db, svals_view(env.ctx@), eval_query(db, svals_view(env.ctx@), tree)->Ok_0, conjs),
        keep(eval_query(db, svals_view(env.ctx@), tree)->Ok_0, conjs_hold(db, svals_view(env.ctx@), conjs)).to_multiset()
            == t.map_values(tr_fn(db, env.inputs@, env.inputs@.len())).to_multiset(),
{
    let ctx = svals_view(env.ctx@);
    let inputs = env.inputs@;
    let n = inputs.len();
    let e = all_tuples(db, inputs, n);
    let tr = tr_fn(db, inputs, n);
    let p = e.map_values(tr);
    assert forall|k: int| 0 <= k < prod_leaves(tree).len() implies leaf_ok(db, ctx, #[trigger] prod_leaves(tree)[k], &inputs[0 + k]) by {
        assert(inputs[0 + k] == inputs[k]);
    }
    lemma_tree(db, ctx, tree, inputs, 0);
    lemma_all_rows(db, inputs, n);
    lemma_all_tuples(db, inputs, n);
    let rows = eval_query(db, ctx, tree)->Ok_0;
    assert(rows.to_multiset() == p.to_multiset());
    assert forall|i: int| 0 <= i < e.len() implies full_tuple(db, inputs, #[trigger] e[i]) by {
        lemma_full_tuple_in(db, inputs, e[i]);
    }
    assert forall|x: Seq<u32>| full_tuple(db, inputs, x) implies e.contains(x) by {
        lemma_full_tuple_in(db, inputs, x);
    }
    assert forall|j: int, i: int| 0 <= j < rows.len() && 0 <= i < conjs.len() implies
        #[trigger] eval_pred(db, ctx + rows[j], conjs[i]) is Ok by {
        let m = lemma_bag_contains(p, rows, j);
        assert(p[m] == tr(e[m]));
        assert(full_tuple(db, inputs, e[m]));
        assert(env_row(db, env, e[m]) == ctx + tr(e[m]));
        assert(eval_pred(db, env_row(db, env, e[m]), conjs[i]) is Ok);
    }
    let f = conjs_hold(db, ctx, conjs);
    let g = |x: Seq<u32>| all_true(db, env, x, conjs);
    lemma_keep_bag(rows, p, f);
    assert forall|i: int| 0 <= i < e.len() implies f(tr(#[trigger] e[i])) == g(e[i]) by {
        let u = e[i];
        assert(env_row(db, env, u) == ctx + tr(u));
        if f(tr(u)) {
            assert forall|c: int| 0 <= c < conjs.len() implies #[trigger] conj_true(db, env, u, conjs[c]) by {
                assert(eval_pred(db, ctx + tr(u), conjs[c]) == Ok::<Truth, SqlError>(Truth::True));
            }
        }
        if g(u) {
            assert forall|c: int| 0 <= c < conjs.len() implies
                #[trigger] eval_pred(db, ctx + tr(u), conjs[c]) == Ok::<Truth, SqlError>(Truth::True) by {
                assert(conj_true(db, env, u, conjs[c]));
            }
        }
    }
    lemma_keep_map(e, tr, f, g);
    let s = tkeep(e, g);
    lemma_tkeep(e, g);
    assert forall|x: Seq<u32>| s.contains(x) <==> t.contains(x) by {
        if s.contains(x) {
            let m = choose|m: int| 0 <= m < s.len() && s[m] == x;
            assert(e.contains(s[m]) && g(s[m]));
            let i = choose|i: int| 0 <= i < e.len() && e[i] == x;
            assert(full_tuple(db, inputs, e[i]));
        }
        if t.contains(x) {
            assert(full_tuple(db, inputs, x) && all_true(db, env, x, conjs));
            assert(e.contains(x));
            let i = choose|i: int| 0 <= i < e.len() && e[i] == x;
            assert(g(e[i]));
        }
    }
    lemma_nodup_same_multiset(s, t);
    lemma_map_multiset(s, t, tr);
}

/// `join_tree_flattening::eval_flat`'s link over a tuple list: a JOIN tree whose conjuncts are total on its inputs (each with a
/// row) and whose spine conditions are low has, as a bag, the rows of the exact tuple list.
pub proof fn lemma_flat_bag_l<'a, 'b>(db: Database, env: &Env<'a, 'b>, gq: Query, t: Seq<Seq<u32>>)
    requires
        env_ok(env, db),
        env.inputs@.len() >= 1,
        prod_leaves(fl_tree(gq)).len() == env.inputs@.len(),
        forall|k: int| 0 <= k < env.inputs@.len() ==> leaf_ok(db, svals_view(env.ctx@), #[trigger] prod_leaves(fl_tree(gq))[k], &env.inputs@[k]),
        conjs_total(db, env, fl_conjs(gq)),
        tl_exact(db, env, fl_conjs(gq), t),
        fl_ok(gq, env.ctx@.len() as nat, db.schema),
        spine_inputs(db, svals_view(env.ctx@), prod_leaves(fl_tree(gq)), env.inputs@),
    ensures
        bag_ok(db, svals_view(env.ctx@), gq, t.map_values(tr_fn(db, env.inputs@, env.inputs@.len()))),
{
    let cv = svals_view(env.ctx@);
    let tree = fl_tree(gq);
    lemma_block_keep_l(db, env, tree, fl_conjs(gq), t);
    lemma_spine_inputs(db, cv, gq, env.inputs@);
    assert(cv.len() == env.ctx@.len());
    lemma_flat_eval(db, cv, gq);
}

pub proof fn lemma_ltups_rows<'a>(db: Database, inputs: Seq<Input<'a>>, iv: Seq<Seq<u32>>, n: int)
    requires 0 <= n,
    ensures ltups(iv, n).map_values(tr_fn(db, inputs, inputs.len())) == lrows(db, inputs, iv, n),
{
    assert(ltups(iv, n).map_values(tr_fn(db, inputs, inputs.len())) =~= lrows(db, inputs, iv, n));
}

/// `dense_group_by::lemma_row_sem2` for row `q` of a list.
#[verifier::spinoff_prover]
pub proof fn lemma_row_sem2l<'a, 'b>(db: Database, env: &Env<'a, 'b>, iv: Seq<Seq<u32>>, n: int, sh: Shape, ksrc: Seq<KSrc>,
    kv: Seq<Expr>, av: Seq<Agg>, q: int)
    requires
        env_ok(env, db),
        lwf(db, env.inputs@, iv, n),
        shape_wf(sh),
        binds2(db, env, sh, ksrc, kv, av),
        0 <= q < n,
        rgood(sh, iv, q),
    ensures
        group_input(db, svals_view(env.ctx@) + lrows(db, env.inputs@, iv, n)[q], kv, av)
            == Ok::<(Row, Row), SqlError>((krow2(db, sh, ksrc, rtup(iv, q)), arow(sh, rtup(iv, q)))),
        agg_args(db, svals_view(env.ctx@) + lrows(db, env.inputs@, iv, n)[q], av) == Ok::<Row, SqlError>(arow(sh, rtup(iv, q))),
{
    hide(eval_expr);
    hide(agg_arg);
    let tup = rtup(iv, q);
    assert(tuple_ok(db, env.inputs@, tup));
    let full = rfull(iv, q);
    if full {
        assert(full_tuple(db, env.inputs@, tup)) by {
            assert forall|k: int| 0 <= k < env.inputs@.len() implies #[trigger] tup[k] < input_len(db, &env.inputs@[k]) by {
                assert(iv[k][q] != NULL_ID);
            }
        }
    }
    let row = svals_view(env.ctx@) + lrows(db, env.inputs@, iv, n)[q];
    assert(env_row(db, env, tup) == row);
    let kr = krow2(db, sh, ksrc, tup);
    let ar = arow(sh, tup);
    let er = expr_results(db, row, kv);
    lemma_expr_results_index(db, row, kv);
    assert forall|p: int| 0 <= p < er.len() implies #[trigger] er[p] == Ok::<Val, SqlError>(kr[p]) by {
        lemma_key_sem2(db, env, sh, ksrc, kv, av, tup, p);
    }
    lemma_collect_all(er, kr);
    let gr = agg_arg_results(db, row, av);
    lemma_agg_arg_results_index(db, row, av);
    assert forall|j: int| 0 <= j < gr.len() implies #[trigger] gr[j] == Ok::<Val, SqlError>(ar[j]) by {
        assert(anull(sh, j, rtup(iv, q)) || nx_spec(sh.exprs@[j], rtup(iv, q)) is Some);
        lemma_arg_sem2(db, env, sh, av, tup, full, j);
    }
    lemma_collect_all(gr, ar);
}

/// `dense_group_by::lemma_rows_facts2p` over a list.
#[verifier::spinoff_prover]
pub proof fn lemma_rows_facts2l<'a, 'b>(db: Database, env: &Env<'a, 'b>, iv: Seq<Seq<u32>>, n: int, sh: Shape, ksrc: Seq<KSrc>,
    kv: Seq<Expr>, av: Seq<Agg>)
    requires
        env_ok(env, db),
        lwf(db, env.inputs@, iv, n),
        shape_wf(sh),
        binds2(db, env, sh, ksrc, kv, av),
        forall|r: int| 0 <= r < n ==> #[trigger] rgood(sh, iv, r),
    ensures
        ({
            let c = svals_view(env.ctx@);
            let rows = lrows(db, env.inputs@, iv, n);
            &&& forall|q: int| 0 <= q < n ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok
            &&& keys_of(db, c, rows, kv, av).len() == n
            &&& gargs_of(db, c, rows, kv, av).len() == n
            &&& forall|q: int| 0 <= q < n ==> #[trigger] keys_of(db, c, rows, kv, av)[q] == krow2(db, sh, ksrc, rtup(iv, q))
            &&& forall|q: int| 0 <= q < n ==> #[trigger] gargs_of(db, c, rows, kv, av)[q] == arow(sh, rtup(iv, q))
            &&& forall|q: int| 0 <= q < n ==> #[trigger] alldig(sh, rtup(iv, q))
        }),
{
    hide(group_input);
    hide(agg_args);
    let c = svals_view(env.ctx@);
    let rows = lrows(db, env.inputs@, iv, n);
    assert forall|q: int| 0 <= q < n implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok by {
        assert(rgood(sh, iv, q));
        lemma_row_sem2l(db, env, iv, n, sh, ksrc, kv, av, q);
    }
    assert forall|q: int| 0 <= q < n implies #[trigger] keys_of(db, c, rows, kv, av)[q] == krow2(db, sh, ksrc, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
        lemma_row_sem2l(db, env, iv, n, sh, ksrc, kv, av, q);
    }
    assert forall|q: int| 0 <= q < n implies #[trigger] gargs_of(db, c, rows, kv, av)[q] == arow(sh, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
        lemma_row_sem2l(db, env, iv, n, sh, ksrc, kv, av, q);
    }
    assert forall|q: int| 0 <= q < n implies #[trigger] alldig(sh, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
    }
}


/// `dense_group_by::merged_out` over a list (the identity order).
#[verifier::spinoff_prover]
pub fn merged_out_l<'a, 'b>(env: &Env<'a, 'b>, Ghost(iv): Ghost<Seq<Seq<u32>>>, Ghost(n): Ghost<int>, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, sh: &Shape, ksrc: &Vec<KSrc>,
    l: CList, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        lwf(db, env.inputs@, iv, n),
        bag_ok(db, svals_view(env.ctx@), input, lrows(db, env.inputs@, iv, n)),
        shape_wf(*sh),
        binds2(db, env, *sh, ksrc@, view_exprs(keys@), view_aggs(aggs@)),
        cl_ok(*sh, iv, 0, n, l),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    hide(kdec2);
    let ghost c = svals_view(env.ctx@);
    let ghost rows = lrows(db, env.inputs@, iv, n);
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    let ghost s = *sh;
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
    }
    let ghost (pv, cv, avv, nv) = (l.pos@, l.cnt@, l.acc@, l.nn@);
    let nk = keys.len();
    // the merged entries: the list's own entries when distinct groups have distinct key rows, else by key set
    let (mc, ma, mn, kcols, okeys, wit) = if crate::agent::aggregation::dense::injective_row_id_keys::check_inj(env, sh, ksrc, Ghost(db), Ghost(kv), Ghost(av)) {
        proof {
            lemma_exact_ent(s, iv, 0, n, pv, cv, avv, nv);
            crate::agent::aggregation::dense::injective_row_id_keys::lemma_mstate_id(db, s, ksrc@, iv, n, pv, cv, avv, nv);
        }
        let CList { pos, cnt: mc, acc: ma, nn: mn } = l;
        // the key columns: row-id keys on tasks when there are many entries
        let posa = Arc::new(pos);
        let kcols = match crate::agent::aggregation::dense::injective_row_id_keys::key_cols_par(env, sh, ksrc, &posa, workers, dispatch, Ghost(db), Ghost(kv),
            Ghost(av)) {
            Some(k) => k,
            None => crate::agent::aggregation::dense::injective_row_id_keys::key_cols2(env, sh, ksrc, &*posa, Ghost(db), Ghost(kv), Ghost(av)),
        };
        let ghost keys2 = Seq::new(pv.len(), |o: int| kdec2(db, s, ksrc@, pv[o] as int));
        let ghost wit2 = Seq::new(pv.len(), |o: int| o);
        proof {
            assert forall|p: int, o: int| 0 <= p < nk && 0 <= o < keys2.len() implies
                (#[trigger] kcols@[p]@[o])@ == keys2[o][p] && sval_ok(kcols@[p]@[o]) by {}
            assert(mstate(db, s, ksrc@, iv, n, pv, pv.len() as int, keys2, wit2, mc@, ma@, mn@));
            assert(mc@.len() == keys2.len());
            assert forall|p: int| 0 <= p < nk implies (#[trigger] kcols@[p])@.len() == keys2.len() by {}
        }
        (mc, ma, mn, kcols, Ghost(keys2), Ghost(wit2))
    } else {
        let (mc, ma, mn, set, wit) = merge_groups(env, sh, ksrc, &l, Ghost(db), Ghost(kv), Ghost(av), Ghost(iv), Ghost(n))?;
        proof {
            lemma_ks_distinct(&set);
        }
        let kcols = set_columns(&set, nk);
        proof {
            assert(mc@.len() == ks_keys(&set).len());
        }
        (mc, ma, mn, kcols, Ghost(ks_keys(&set)), wit)
    };
    proof {
        assert(mstate(db, s, ksrc@, iv, n, pv, pv.len() as int, okeys@, wit@, mc@, ma@, mn@));
        assert(mc@.len() == okeys@.len());
        assert(kcols@.len() == nk);
        assert(forall|p: int| 0 <= p < nk ==> (#[trigger] kcols@[p])@.len() == okeys@.len());
        assert(forall|p: int, o: int| 0 <= p < nk && 0 <= o < okeys@.len() ==>
            (#[trigger] kcols@[p]@[o])@ == okeys@[o][p] && sval_ok(kcols@[p]@[o]));
        assert(forall|g1: int, g2: int| 0 <= g1 < okeys@.len() && 0 <= g2 < okeys@.len() && g1 != g2 ==> okeys@[g1] != okeys@[g2]);
    }
    let ghost wv = wit@;
    let ghost (mcv, mav, mnv) = (mc@, ma@, mn@);
    let ghost outkeys = okeys@;
    let m = mc.len();
    if m >= 0x4000_0000 {
        return None;
    }
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost args = gargs_of(db, c, rows, kv, av);
    let ghost f = gcol_of(ks, args, outkeys, n);
    proof {
        lemma_exact_ent(s, iv, 0, n, pv, cv, avv, nv);
        assert(mav.len() == mcv.len() * s.na);
        assert(mnv.len() == nnlen(s, mcv.len() as int));
    }
    proof {
        lemma_rows_facts2l(db, env, iv, n, s, ksrc@, kv, av);
        lemma_merged_keys(db, env, s, ksrc@, kv, av, iv, ks, n, pv, cv, avv, nv, outkeys, wv, mcv, mav, mnv);
        assert forall|j: int| 0 <= j < s.na implies #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j]) by {
            assert(agg_bound(db, env, av[j], s.exprs@[j], s.tys@[j], s.ops@[j], s.anul@[j]));
        }
        assert forall|q: int| 0 <= q < n implies #[trigger] args[q] == arow(s, rtup(iv, q)) by {}
        lemma_merged_cells(db, s, ksrc@, iv, ks, args, n, pv, outkeys, wv, mcv, mav, mnv, av);
        assert(cells_all(s, av, mcv, mav, mnv, f, mcv.len() as int));
    }
    let na = aggs.len();
    let mut cols = kcols;
    let ghost kc = cols@;
    if !agg_columns(sh, aggs, &mc, &ma, &mn, &mut cols, nk, Ghost(f)) {
        return None;
    }
    proof {
        assert forall|p: int, o: int| 0 <= p < nk && 0 <= o < m implies
            (#[trigger] cols@[p]@[o])@ == outkeys[o][p] && sval_ok(cols@[p]@[o]) by {
            assert(cols@[p] == kc[p]);
        }
        assert forall|q: int| 0 <= q < nk + na implies (#[trigger] cols@[q])@.len() == m by {
            if q >= nk {
                assert(cols@[nk + (q - nk)] == cols@[q]);
            } else {
                assert(cols@[q] == kc[q]);
            }
        }
    }
    let width = cols.len();
    let out = MRel { width, len: m, cols };
    proof {
        assert(m < 0x4000_0000);
        assert forall|q: int, o: int| 0 <= q < out.width && 0 <= o < out.len implies sval_ok(#[trigger] out.cols@[q]@[o]) by {
            if q >= nk {
                assert(out.cols@[nk + (q - nk)] == out.cols@[q]);
            }
        }
        assert(mrel_wf(&out));
        assert forall|p: int, o: int| 0 <= p < nk && 0 <= o < outkeys.len() implies (#[trigger] out.cols@[p]@[o])@ == outkeys[o][p] by {}
        lemma_out_rows(&out, outkeys, av, ks, args, n, nk as int);
        assert(ks.take(n) =~= ks);
        assert(args.take(n) =~= args);
        assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] aggs_order_free(av, group_members(ks, args, outkeys[o])) by {
            lemma_cells_order_free(s, av, mcv, mav, mnv, f, mcv.len() as int, o);
            assert forall|q: int| 0 <= q < av.len() implies #[trigger] agg_order_free(av[q], column(group_members(ks, args, outkeys[o]), q)) by {
                assert(f(o, q) == column(group_members(ks, args, outkeys[o]), q));
            }
        }
        let aggrows = Seq::new(outkeys.len(), |o: int| agg_tail(&out, nk as int, na as int, o));
        lemma_group_link(db, c, rows, input, kv, av, ktags2(ksrc@), outkeys, aggrows, mrel_rows(&out));
    }
    Some(out)
}

} // verus!
