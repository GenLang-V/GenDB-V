//! LEFT JOIN of a tuple list over one base table with a base table, every ON conjunct a key equality between
//! dictionary-coded text columns (`TCol::Dk`) of the two tables: the keys become exact packed codes in the right
//! table's code space (`dictionary_join_keys`), the right table's distinct codes dense ids through the partitioned set (`partitioned_code_set`,
//! `dense_code_ids`, built and looked up on worker tasks), and the LEFT JOIN is `left_join::probe_join_a` over the dense
//! ids, which decide the ON condition exactly (no condition is evaluated per pair). When the shape does not apply
//! the left source is handed back unchanged.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::relation::null_row;
use crate::schema::schema_spec;
use crate::exec::ast::*;
use crate::flat_tables::TABLE_COUNT;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::left::left_join::{
    NO_CODE, codes_sound, rest_sound, rest_pair, on_total, all_conj_true, concat_posmap, probe_join_a,
    lemma_left_join_link, lemma_prefix_right
};
use crate::agent::joins::left::index_left_join::{table_posmap, lemma_base_tuple};
use crate::agent::joins::left::dictionary_join_keys::*;
use crate::agent::joins::left::partitioned_code_set::*;
use crate::agent::joins::left::dense_code_ids::*;
use crate::agent::joins::anti::anti_join_correctness::on_keys_ok;
use crate::agent::joins::anti::anti_join::{on_keys, key_setup, kcols_ok, lemma_pair, lrow_of};
use crate::agent::joins::from_block::lemma_and_le;
use crate::agent::relations::sources::{Src, src_ok};

verus! {

/// What the dictionary-key LEFT JOIN returns.
pub enum DkOut<'a> {
    /// The LEFT JOIN (`None`: a worker failed or a bound was reached after the left source was consumed).
    Done(Option<Src<'a>>),
    /// Not this shape: the left source, unchanged.
    Back(Src<'a>),
}

fn ident_ids(n: usize) -> (v: Vec<u32>)
    requires n < NULL_ID,
    ensures v@.len() == n, forall|j: int| 0 <= j < n ==> #[trigger] v@[j] == j as u32,
{
    let mut v: Vec<u32> = Vec::with_capacity(n);
    let mut j: usize = 0;
    while j < n
        invariant n < NULL_ID, j <= n, v@.len() == j, forall|x: int| 0 <= x < j ==> #[trigger] v@[x] == x as u32,
        decreases n - j,
    {
        v.push(j as u32);
        j = j + 1;
    }
    v
}

pub proof fn lemma_ident_rows<'a>(db: Database, tabs: &Tables, t: usize, rin: Seq<Input<'a>>, rrs: &RowSet)
    requires
        tables_ok(tabs, db),
        t < TABLE_COUNT,
        rin == seq![Input::<'a>::Base(t)],
        rrs.n == tabs.rows@[t as int],
        rrs.n < NULL_ID,
        rrs.ids@.len() == 1,
        rrs.ids@[0]@.len() == rrs.n,
        forall|j: int| 0 <= j < rrs.n ==> #[trigger] rrs.ids@[0]@[j] == j as u32,
    ensures
        rowset_wf(db, rin, rrs),
        src_rows(db, rin, rrs) == db.tables[t as int],
{
    assert(table_ok(tabs, db, t as int));
    assert forall|r: int| 0 <= r < rrs.n implies tuple_ok(db, rin, #[trigger] src_tuple(rrs, r))
        && tuple_row(db, rin, src_tuple(rrs, r)) == db.tables[t as int][r] by {
        assert(src_tuple(rrs, r) =~= seq![r as u32]);
        lemma_base_tuple(db, rin, t, r as u32);
    }
    assert(src_rows(db, rin, rrs) =~= db.tables[t as int]);
}

pub proof fn lemma_dense_present(parts: Seq<PartSet>, offs: Seq<u64>, np: u64, all: Seq<u64>, b: u64, d: u64)
    requires
        pset_ok(parts, all, np),
        offs_ok(parts, offs, np),
        dense_ok(parts, offs, np, all, b, d),
        b != NO_CODE,
        in_all(all, b),
    ensures
        d != NO_CODE,
        (d as int) < offs[np + 1],
{
    let p = part_of(b, np) as int;
    lemma_and_le(hmix(b), np);
    let pos = choose|pos: int| is_first(parts[p].keys@, b, pos) && d as int == offs[p] + pos;
    assert(offs[p + 1] == offs[p] + parts[p].keys@.len());
    lemma_offs_mono(parts, offs, np, p + 1, np + 1);
}

/// The dense ids decide the ON condition of every pair: total, sound codes, nothing left per pair.
pub proof fn lemma_dk_sound<'a>(db: Database, tabs: &Tables, c: Row, onp: Pred, ks: Seq<(usize, usize)>, t0: usize, t: usize,
    pks: Seq<PKey>, bks: Seq<BKey>, lin: Seq<Input<'a>>, lrs: &RowSet, rrows: Seq<Row>, parts: Seq<PartSet>, offs: Seq<u64>,
    np: u64, all: Seq<u64>, ld: Seq<u64>, rd: Seq<u64>, cap: int)
    requires
        tables_ok(tabs, db),
        t0 < TABLE_COUNT,
        t < TABLE_COUNT,
        tabs.rows@[t0 as int] > 0,
        tabs.rows@[t as int] > 0,
        tabs.rows@[t0 as int] < NULL_ID,
        lin == seq![Input::<'a>::Base(t0)],
        rowset_wf(db, lin, lrs),
        lrs.ids@.len() == 1,
        rrows == db.tables[t as int],
        on_keys_ok(onp, ks, c.len(), c.len() + table_width(t0 as int), c.len() + table_width(t0 as int) + table_width(t as int)),
        kcols_ok(tabs, t0 as int, t as int, c.len() as int, table_width(t0 as int) as int, ks, pks, bks),
        pkeys_wf(pks, tabs.rows@[t0 as int] as int),
        bkeys_wf(bks, tabs.rows@[t as int] as int),
        keys_agree(pks, bks),
        all == Seq::new(tabs.rows@[t as int] as nat, |j: int| bcode(bks, j)),
        pset_ok(parts, all, np),
        offs_ok(parts, offs, np),
        ldense(parts, offs, np, all, pks, lrs.ids@[0]@, 0, lrs.n as int, ld),
        rdense(parts, offs, np, all, bks, 0, tabs.rows@[t as int] as int, rd),
        offs[np + 1] <= cap,
    ensures ({
        let lrows = src_rows(db, lin, lrs);
        &&& on_total(db, c, lrows, rrows, onp)
        &&& codes_sound(db, c, lrows, rrows, onp, ld, rd)
        &&& rest_sound(db, c, lrows, rrows, onp, Seq::<Pred>::empty(), ld, rd)
        &&& forall|i: int| 0 <= i < lrs.n ==> #[trigger] ld[i] == NO_CODE || (ld[i] as int) < cap
    }),
{
    let lrows = src_rows(db, lin, lrs);
    let lids = lrs.ids@[0]@;
    assert(table_ok(tabs, db, t0 as int));
    assert(table_ok(tabs, db, t as int));
    assert forall|i: int| 0 <= i < lrs.n implies #[trigger] lrows[i] == lrow_of(db, t0 as int, lids[i])
        && (lids[i] == NULL_ID || (lids[i] as int) < tabs.rows@[t0 as int]) by {
        let id = lids[i];
        assert(tuple_ok(db, lin, src_tuple(lrs, i)));
        assert(src_tuple(lrs, i) =~= seq![id]);
        lemma_base_tuple(db, lin, t0, id);
    }
    assert forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() implies {
        &&& #[trigger] eval_pred(db, c + lrows[i] + rrows[j], onp) is Ok
        &&& (eval_pred(db, c + lrows[i] + rrows[j], onp) == Ok::<Truth, SqlError>(Truth::True))
            == (ld[i] != NO_CODE && rd[j] == ld[i])
    } by {
        let id = lids[i];
        assert(lrows[i] == lrow_of(db, t0 as int, id));
        lemma_pair(db, tabs, c, onp, ks, t0, t, pks, bks, id, j);
        let pc = pcode(pks, id);
        let bc = bcode(bks, j);
        assert(dense_ok(parts, offs, np, all, pcode(pks, lids[0 + i]), ld[i]));
        assert(dense_ok(parts, offs, np, all, bcode(bks, 0 + j), rd[j]));
        if bc != NO_CODE {
            assert(all[j] == bc);
            assert(in_all(all, bc));
            lemma_dense_present(parts, offs, np, all, bc, rd[j]);
        }
        if pc != NO_CODE && pc == bc {
            lemma_dense_eq(parts, offs, np, all, bc, rd[j], pc, ld[i]);
        }
        if ld[i] != NO_CODE && rd[j] == ld[i] {
            lemma_dense_eq(parts, offs, np, all, pc, ld[i], bc, rd[j]);
            assert(pc != NO_CODE);
        }
    }
    assert forall|i: int| 0 <= i < lrs.n implies #[trigger] ld[i] == NO_CODE || (ld[i] as int) < cap by {
        assert(dense_ok(parts, offs, np, all, pcode(pks, lids[0 + i]), ld[i]));
        if ld[i] != NO_CODE {
            lemma_dense_eq(parts, offs, np, all, pcode(pks, lids[i]), ld[i], pcode(pks, lids[i]), ld[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() implies
        #[trigger] rest_pair(db, c, lrows, rrows, onp, Seq::<Pred>::empty(), ld, rd, i, j) by {
        assert(eval_pred(db, c + lrows[i] + rrows[j], onp) is Ok);
        assert(all_conj_true(db, c + lrows[i] + rrows[j], Seq::<Pred>::empty()));
    }
}

/// `left LEFT JOIN right ON on` through dense ids of dictionary-coded keys (see the module header); the left source
/// `ls` is evaluated already.
pub fn dk_left_join<'a>(ls: Src<'a>, left: &'a EQuery, right: &'a EQuery, on: &'a EPred, ctx: &Vec<SVal<'a>>, tabs: &Tables,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: DkOut<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        src_ok(db, tabs, ctx@, &ls, view_query(*left)),
        ls.posmap@.len() == query_arity(db.schema, view_query(*left)),
    ensures
        r matches DkOut::Done(Some(s)) ==> src_ok(db, tabs, ctx@, &s, Query::LeftJoin { left: Box::new(view_query(*left)),
                right: Box::new(view_query(*right)), on: view_pred(*on) })
            && s.posmap@.len() == query_arity(db.schema, view_query(*left)) + query_arity(db.schema, view_query(*right)),
        r matches DkOut::Back(b) ==> b == ls,
{
    let t = match right { EQuery::Table(x) => *x, _ => { return DkOut::Back(ls); } };
    if t >= TABLE_COUNT {
        return DkOut::Back(ls);
    }
    proof {
        assert(table_ok(tabs, db, t as int));
    }
    let nr = tabs.rows[t];
    if nr == 0 || nr >= NULL_ID as usize || ls.inputs.len() != 1 || ls.rs.ids.len() != 1 || ls.rs.n >= NULL_ID as usize {
        return DkOut::Back(ls);
    }
    let t0o = match &ls.inputs[0] { Input::Base(x) => Some(*x), _ => None };
    let t0 = match t0o { Some(x) => x, None => { return DkOut::Back(ls); } };
    proof {
        assert(ls.inputs@[0] == Input::<'a>::Base(t0));
        assert(input_wf(db, &ls.inputs@[0]));
        assert(table_ok(tabs, db, t0 as int));
    }
    let n0 = tabs.rows[t0];
    let wl = tabs.ncols[t0];
    let wr = tabs.ncols[t];
    let nctx = ctx.len();
    if n0 == 0 || n0 >= NULL_ID as usize || nctx > usize::MAX - wl || nctx + wl > usize::MAX - wr {
        return DkOut::Back(ls);
    }
    let ks = match on_keys(on, nctx, nctx + wl, nctx + wl + wr) { Some(k) => k, None => { return DkOut::Back(ls); } };
    let (pk, bk) = match key_setup(tabs, t0, t, nctx, wl, wr, &ks, workers, dispatch, Ghost(db)) { Some(x) => x, None => { return DkOut::Back(ls); } };
    proof {
        assert(ls.inputs@ =~= seq![Input::<'a>::Base(t0)]);
        assert(view_query(*right) == Query::Table(t as nat));
        assert(query_arity(db.schema, view_query(*right)) == wr);
        assert(ls.inputs@[0] == Input::<'a>::Base(t0));
        assert(prefix_width(ls.inputs@, 0) == 0);
        assert(prefix_width(ls.inputs@, 1) == wl);
    }
    DkOut::Done(dk_join_run(ls, Ghost(view_query(*left)), t0, t, wl, wr, &ks, pk, bk, on, ctx, tabs, workers, dispatch, Ghost(db)))
}

/// The LEFT JOIN of the evaluated left source (one base input `t0`, bag-equal to `lq`) with table `t` through dense ids
/// of the keys (`None`: a worker failed or a bound was reached).
pub fn dk_join_run<'a>(ls: Src<'a>, Ghost(lq): Ghost<Query>, t0: usize, t: usize, wl: usize, wr: usize, ks: &Vec<(usize, usize)>,
    pk: Vec<PKey>, bk: Vec<BKey>, on: &'a EPred, ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>) -> (r: Option<Src<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        src_ok(db, tabs, ctx@, &ls, lq),
        ls.inputs@ == seq![Input::<'a>::Base(t0)],
        ls.rs.ids@.len() == 1,
        ls.rs.n < NULL_ID,
        t0 < TABLE_COUNT,
        t < TABLE_COUNT,
        0 < tabs.rows@[t0 as int] < NULL_ID,
        0 < tabs.rows@[t as int] < NULL_ID,
        wl == table_width(t0 as int),
        wr == table_width(t as int),
        on_keys_ok(view_pred(*on), ks@, ctx@.len() as nat, (ctx@.len() + wl) as nat, (ctx@.len() + wl + wr) as nat),
        kcols_ok(tabs, t0 as int, t as int, ctx@.len() as int, wl as int, ks@, pk@, bk@),
        pkeys_wf(pk@, tabs.rows@[t0 as int] as int),
        bkeys_wf(bk@, tabs.rows@[t as int] as int),
        keys_agree(pk@, bk@),
    ensures
        r matches Some(s) ==> src_ok(db, tabs, ctx@, &s, Query::LeftJoin { left: Box::new(lq),
                right: Box::new(Query::Table(t as nat)), on: view_pred(*on) })
            && s.posmap@.len() == wl + wr,
{
    proof {
        assert(table_ok(tabs, db, t0 as int));
        assert(table_ok(tabs, db, t as int));
    }
    let nr = tabs.rows[t];
    let n0 = tabs.rows[t0];
    let ghost c = svals_view(ctx@);
    let ghost onp = view_pred(*on);
    let ghost lin = ls.inputs@;
    let ghost rin = seq![Input::<'a>::Base(t)];
    let ghost pks = pk@;
    let ghost bks = bk@;
    let ghost all = Seq::new(nr as nat, |j: int| bcode(bks, j));
    proof {
        assert(lin =~= seq![Input::<'a>::Base(t0)]);
        assert(c.len() == ctx@.len());
    }
    let ba = Arc::new(bk);
    let (parts, np) = match build_pset(&ba, nr, Ghost(pks), Ghost(n0 as int), workers, dispatch) {
        Some(x) => x,
        None => { return None; },
    };
    let offs = match part_offsets(&parts, np, Ghost(all)) { Some(o) => o, None => { return None; } };
    let cap0 = offs[np as usize + 1];
    let ghost os = offs@;
    let ghost ps = parts@;
    let pa = Arc::new(parts);
    let oa = Arc::new(offs);
    let rd = match right_dense(&ba, Ghost(pks), Ghost(n0 as int), nr, &pa, &oa, np, Ghost(all), workers, dispatch) {
        Some(v) => v,
        None => { return None; },
    };
    let Src { inputs: linputs, posmap: lpm, rs: lrs } = ls;
    let ghost lrs0 = lrs;
    proof {
        assert forall|i: int| 0 <= i < lrs0.ids@[0]@.len() implies #[trigger] lrs0.ids@[0]@[i] == NULL_ID
            || (lrs0.ids@[0]@[i] as int) < n0 by {
            assert(tuple_ok(db, lin, src_tuple(&lrs0, i)));
            assert(src_tuple(&lrs0, i)[0] == lrs0.ids@[0]@[i]);
            assert(input_len(db, &lin[0]) == n0);
        }
    }
    let la = Arc::new(lrs);
    let ka = Arc::new(pk);
    let ld = match left_dense(&ka, Ghost(n0 as int), &la, &pa, &oa, np, Ghost(all), workers, dispatch) {
        Some(v) => v,
        None => { return None; },
    };
    let mut rids: Vec<Vec<u32>> = Vec::new();
    rids.push(ident_ids(nr));
    let rrs = RowSet { n: nr, ids: rids };
    let rpm = table_posmap(t, wr, Ghost(db));
    let pm = concat_posmap(&lpm, &rpm, 1, Ghost(lin), Ghost(rin));
    let mut inputs = linputs;
    inputs.push(Input::Base(t));
    let cap: usize = if cap0 == 0 { 1 } else { cap0 as usize };
    let empty: Vec<&'a EPred> = Vec::new();
    proof {
        assert(inputs@ =~= lin + rin);
        lemma_ident_rows(db, tabs, t, rin, &rrs);
        assert(*la == lrs0);
        lemma_dk_sound(db, tabs, c, onp, ks@, t0, t, pks, bks, lin, &lrs0, src_rows(db, rin, &rrs), ps, os, np, all, ld@, rd@,
            cap as int);
        assert(conj_views(empty@) =~= Seq::<Pred>::empty());
        assert forall|k: int| 0 <= k < inputs@.len() implies input_wf(db, #[trigger] &inputs@[k]) by {
            if k == 0 { assert(inputs@[0] == lin[0]); } else { assert(inputs@[1] == Input::<'a>::Base(t)); }
        }
    }
    let out = {
        let env = Env { ctx, tabs, inputs: &inputs, posmap: &pm };
        match probe_join_a(&env, on, &empty, la, rrs, ld, &rd, cap, workers, dispatch, Ghost(db), Ghost(lin), Ghost(rin)) {
            Some(o) => o,
            None => { return None; },
        }
    };
    proof {
        let lrows = src_rows(db, lin, &lrs0);
        let rrows = db.tables[t as int];
        assert(rin[0] == Input::<'a>::Base(t));
        assert(prefix_width(rin, 0) == 0);
        assert(input_width(&rin[0]) == wr);
        assert(prefix_width(rin, 1) == wr);
        assert(query_arity(db.schema, Query::Table(t as nat)) == wr);
        assert(eval_query(db, c, Query::Table(t as nat)) == Ok::<Relation, SqlError>(rrows));
        lemma_left_join_link(db, c, lq, Query::Table(t as nat), onp, lrows, rrows, src_rows(db, inputs@, &out));
        lemma_prefix_right(lin, rin, 1);
        assert(lin[0] == Input::<'a>::Base(t0));
        assert(prefix_width(lin, 0) == 0);
        assert(prefix_width(lin, 1) == wl);
    }
    Some(Src { inputs, posmap: pm, rs: out })
}

} // verus!
