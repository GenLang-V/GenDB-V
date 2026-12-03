//! A correlated scalar subquery evaluated once per group of the rows of one input (`subquery_conjunct_plans::SubEntry::MemoCmp`).
//! For a conjunct `a op (q)` (or `(q) op a`) whose subquery `q` reads, besides the outer context, only positions of
//! one input `k` of the block (`allowed_column_references`, at any depth), the subquery's outcome on a tuple depends only on those
//! positions (locality, `engine_link::locality::lemma_query_local`, hazard H4). The rows of `k` are put into groups
//! whose members agree on those positions: every row its own group when `k` is small (`GMode::Id`), or the
//! dictionary code of the one position read when that position is a dictionary-coded text column of a base table
//! (`GMode::Codes`; every row's value is its code's entry). The subquery is evaluated once per group, in the
//! context of the outer context followed by the group's values at the positions read (NULL elsewhere), and must
//! give a scalar (no row: NULL; one row: its first value) comparable with the operand's class; each tuple then
//! compares its operand with its group's scalar. Every group of every row is evaluated, so the conjunct is total on
//! every full tuple (H1: a filter may skip rows).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::subqueries::subquery_plans::{cmp_view, total_info, lemma_cmp_tuple};
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::execution::query_evaluator::eval_q;
use crate::engine_link::classes::{VClass, row_in, in_class, expr_info, comparable};
use crate::engine_link::classes_exec_ops::{const_class_exec, comparable_exec};
use crate::engine_link::classes_values::lemma_const_class;
use crate::engine_link::locality::{Reads, env_agree, db_agree, col_read_ok, query_reads, lemma_query_local};
use crate::engine_link::bag::lemma_bag_contains;
use crate::agent::storage_access::base_tables::{TCol, tcol_value, tcol_wf, table_ok, table_width};
use crate::agent::planning::allowed_column_references::{allow_ok, query_rd, col_query};
use vstd::slice::slice_subrange;
use crate::agent::filters::scan_kernels::null_ids;
use crate::agent::relations::tuple_lists::input_len_exec;
use crate::agent::relations::conjunct_reads::{lemma_env_col, lemma_env_same_col};
use crate::agent::planning::subquery_conjunct_plans::{
    GMode, Memo, SubEntry, cmp_const_ok, entry_total, gid_of, memo_wf, mode_wf, sub_entry_ok
};
use crate::agent::aggregation::having_recognition::scalar_of;

verus! {

/// Most groups evaluated (each one evaluation of the subquery).
pub const MEMO_MAX: usize = 64;

pub proof fn lemma_gid_range<'a, 'b>(db: Database, env: &Env<'a, 'b>, mode: GMode, k: usize, g: nat, tup: Seq<u32>)
    requires mode_wf(db, env, mode, k, g), full_tuple(db, env.inputs@, tup),
    ensures 0 <= gid_of(mode, k, tup) < g,
{
    assert(tup[k as int] < input_len(db, &env.inputs@[k as int]));
    match mode {
        GMode::Id => {},
        GMode::Codes(c) => { assert((c@[tup[k as int] as int] as int) < g); },
    }
}

/// The scalar of the tuple's group (`None`: not a full tuple's row).
pub fn memo_val<'a, 'b, 'c>(mm: &Memo<'c>, env: &Env<'a, 'b>, tup: &Vec<u32>, Ghost(db): Ghost<Database>) -> (r: Option<SVal<'c>>)
    requires
        memo_wf(db, env, *mm),
        tuple_ok(db, env.inputs@, tup@),
        full_tuple(db, env.inputs@, tup@),
    ensures
        r matches Some(c) ==> 0 <= gid_of(mm.mode, mm.k, tup@) < mm.vals@.len() && c == mm.vals@[gid_of(mm.mode, mm.k, tup@)],
{
    proof { lemma_gid_range(db, env, mm.mode, mm.k, mm.vals@.len(), tup@); }
    let r = tup[mm.k] as usize;
    let g = match &mm.mode {
        GMode::Id => r,
        GMode::Codes(c) => c[r] as usize,
    };
    Some(mm.vals[g])
}

/// The plan's facts on one full tuple: the conjunct is the comparison with the scalar `c`, and it does not err.
pub open spec fn memo_tuple_ok<'a, 'b, 'c>(db: Database, env: &Env<'a, 'b>, p: Pred, op: CmpOp, a: EExpr, flip: bool, c: SVal<'c>,
    tup: Seq<u32>) -> bool {
    &&& cmp_const_ok(db, env_row(db, env, tup), p, op, a, c, flip)
    &&& eval_pred(db, env_row(db, env, tup), p) is Ok
}

/// What a subquery reading the outer context and the marked positions `pos` (of the block's row) may read.
pub open spec fn pos_reads(c0: nat, pos: Seq<bool>) -> Reads {
    Reads { n: c0 + pos.len(), ctx: |i: nat| i < c0 || (i < c0 + pos.len() && pos[i - c0]), tables: |t: nat| true }
}

pub open spec fn pos_in<'a, 'b>(env: &Env<'a, 'b>, pos: Seq<bool>, k: usize) -> bool {
    &&& pos.len() == env.posmap@.len()
    &&& forall|x: int| 0 <= x < pos.len() && #[trigger] pos[x] ==> env.posmap@[x].0 == k
}

/// The group context `cd` agrees with every full tuple of group `d` on what the subquery reads.
pub open spec fn ctx_of_group<'a, 'b, 'c>(db: Database, env: &Env<'a, 'b>, pos: Seq<bool>, mode: GMode, k: usize, d: int,
    cd: Seq<SVal<'c>>) -> bool {
    forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] gid_of(mode, k, tup) == d ==>
        env_agree(env_row(db, env, tup), svals_view(cd), pos_reads(env.ctx@.len() as nat, pos))
}

proof fn lemma_group_scalar<'a, 'b, 'c>(db: Database, env: &Env<'a, 'b>, pos: Seq<bool>, mode: GMode, k: usize, d: int,
    cd: Seq<SVal<'c>>, q: Query, m: &MRel<'c>, c: SVal<'c>, tup: Seq<u32>)
    requires
        env_ok(env, db),
        ctx_of_group(db, env, pos, mode, k, d, cd),
        full_tuple(db, env.inputs@, tup),
        gid_of(mode, k, tup) == d,
        query_reads(q, pos_reads(env.ctx@.len() as nat, pos)),
        mrel_wf(m),
        bag_ok(db, svals_view(cd), q, mrel_rows(m)),
        m.len == 0 && c is Null || m.len == 1 && m.width >= 1 && c == m.cols@[0]@[0],
    ensures
        eval_expr(db, env_row(db, env, tup), Expr::Subquery(Box::new(q))) == Ok::<Val, SqlError>(c@),
{
    let row = env_row(db, env, tup);
    let r = pos_reads(env.ctx@.len() as nat, pos);
    assert(env_agree(row, svals_view(cd), r));
    assert(db_agree(db, db, r));
    lemma_query_local(db, db, row, svals_view(cd), q, r);
    let rows = eval_query(db, row, q)->Ok_0;
    let mrows = mrel_rows(m);
    rows.to_multiset_ensures();
    mrows.to_multiset_ensures();
    assert(rows.len() == m.len);
    if m.len == 1 {
        let j = lemma_bag_contains(rows, mrows, 0);
        assert(j == 0);
        assert(mrows[0] == mrel_row(m, 0));
        assert(rows[0][0] == m.cols@[0]@[0]@);
    }
}

/// Input `k` is base table `t`, the one marked position `i0` is its column `col`, a dictionary-coded column whose
/// row `r` holds entry `codes[r]` of the `offs.len() - 1` entries.
pub open spec fn dict_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pos: Seq<bool>, k: usize, i0: usize, codes: &'static [u8],
    offs: &'static [u32], bytes: &'static [u8], t: usize, col: usize) -> bool {
    &&& k < env.inputs@.len()
    &&& env.inputs@[k as int] == Input::<'a>::Base(t)
    &&& t < crate::flat_tables::TABLE_COUNT
    &&& i0 < pos.len()
    &&& pos.len() == env.posmap@.len()
    &&& forall|x: int| 0 <= x < pos.len() && #[trigger] pos[x] ==> x == i0
    &&& env.posmap@[i0 as int] == (k, col)
    &&& col < table_width(t as int)
    &&& 1 <= offs@.len()
    &&& codes@.len() == db.tables[t as int].len()
    &&& forall|d: int| 0 <= d < offs@.len() - 1 ==> #[trigger] offs@[d] <= offs@[d + 1] <= bytes@.len()
    &&& forall|r: int| 0 <= r < codes@.len() ==> (#[trigger] codes@[r] as int) < offs@.len() - 1
    &&& forall|r: int| 0 <= r < codes@.len() ==> #[trigger] db.tables[t as int][r][col as int]
            == Val::Text(bytes@.subrange(offs@[codes@[r] as int] as int, offs@[codes@[r] as int + 1] as int))
}

proof fn lemma_code_group<'a, 'b, 'c>(db: Database, env: &Env<'a, 'b>, pos: Seq<bool>, k: usize, i0: usize, codes: &'static [u8],
    offs: &'static [u32], bytes: &'static [u8], t: usize, col: usize, d: int, cd: Seq<SVal<'c>>)
    requires
        env_ok(env, db),
        dict_ok(db, env, pos, k, i0, codes, offs, bytes, t, col),
        0 <= d < offs@.len() - 1,
        cd.len() == env.ctx@.len() + env.posmap@.len(),
        forall|j: int| 0 <= j < env.ctx@.len() ==> cd[j] == env.ctx@[j],
        cd[env.ctx@.len() + i0]@ == Val::Text(bytes@.subrange(offs@[d] as int, offs@[d + 1] as int)),
    ensures
        ctx_of_group(db, env, pos, GMode::Codes(codes), k, d, cd),
{
    let c0 = env.ctx@.len();
    let r = pos_reads(c0 as nat, pos);
    assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] gid_of(GMode::Codes(codes), k, tup) == d implies
        env_agree(env_row(db, env, tup), svals_view(cd), r) by {
        assert forall|kk: int| 0 <= kk < env.inputs@.len() implies (#[trigger] tup[kk] == NULL_ID || tup[kk] < input_len(db, &env.inputs@[kk])) by {
            assert(tup[kk] < input_len(db, &env.inputs@[kk]));
        }
        assert(tuple_ok(db, env.inputs@, tup));
        crate::agent::relations::inputs_and_tuples::lemma_tuple_row_k(db, env.inputs@, tup, env.inputs@.len());
        let row = env_row(db, env, tup);
        let y = svals_view(cd);
        assert(row.len() == c0 + env.posmap@.len()) by {
            assert(svals_view(env.ctx@).len() == c0);
        }
        assert forall|j: int| 0 <= j < row.len() && col_read_ok(j as nat, r) implies #[trigger] row[j] == y[j] by {
            if j < c0 {
                assert(row[j] == svals_view(env.ctx@)[j]);
            } else {
                assert(pos[j - c0]);
                assert(j - c0 == i0);
                lemma_env_col(db, env, tup, j);
                let id = tup[k as int];
                assert(id < input_len(db, &env.inputs@[k as int]));
                assert(slot_row(db, &env.inputs@[k as int], id) == db.tables[t as int][id as int]);
                assert(codes@[id as int] as int == d);
                assert(row[j] == db.tables[t as int][id as int][col as int]);
                assert(y[j] == cd[j]@);
            }
        }
    }
}

/// The group context of group `d`: the outer context, then at every marked position the group's value (the value
/// of row `d` of input `k` (`Id`), or dictionary entry `d` (`Codes`, one marked position)), NULL elsewhere.
fn group_ctx<'a, 'b>(env: &Env<'a, 'b>, pos: &Vec<bool>, mode: &GMode, k: usize, d: usize, i0: usize,
    Ghost(db): Ghost<Database>) -> (r: Option<Vec<SVal<'a>>>)
    requires
        env_ok(env, db),
        pos_in(env, pos@, k),
        k < env.inputs@.len(),
        *mode is Id ==> (d as int) < input_len(db, &env.inputs@[k as int]),
        env.ctx@.len() + env.posmap@.len() <= usize::MAX,
        match *mode {
            GMode::Id => true,
            GMode::Codes(cs) => i0 < pos@.len() && forall|x: int| 0 <= x < pos@.len() && #[trigger] pos@[x] ==> x == i0,
        },
    ensures
        r matches Some(cd) ==> svals_ok(cd@) && cd@.len() == env.ctx@.len() + env.posmap@.len()
            && (forall|j: int| 0 <= j < env.ctx@.len() ==> cd@[j] == env.ctx@[j])
            && (*mode is Id ==> ctx_of_group(db, env, pos@, *mode, k, d as int, cd@)),
{
    let c0 = env.ctx.len();
    let w = env.posmap.len();
    let n = env.inputs.len();
    let mut st = null_ids(n);
    st.set(k, d as u32);
    let ghost stv = st@;
    let mut cd: Vec<SVal<'a>> = Vec::with_capacity(c0);
    let mut i: usize = 0;
    while i < c0
        invariant
            c0 == env.ctx@.len(),
            svals_ok(env.ctx@),
            i <= c0,
            cd@.len() == i,
            forall|j: int| 0 <= j < i ==> cd@[j] == env.ctx@[j],
        decreases c0 - i,
    {
        cd.push(env.ctx[i]);
        i = i + 1;
    }
    match mode {
        GMode::Id => {
            proof {
                assert(stv.len() == n);
                assert forall|x: int| 0 <= x < n implies (#[trigger] stv[x] == NULL_ID || stv[x] < input_len(db, &env.inputs@[x])) by {
                    if x == k as int {} else {}
                }
                assert(tuple_ok(db, env.inputs@, stv));
            }
            let mut x: usize = 0;
            while x < w
                invariant
                    env_ok(env, db),
                    c0 + w <= usize::MAX,
                    c0 == env.ctx@.len(),
                    w == env.posmap@.len(),
                    pos_in(env, pos@, k),
                    tuple_ok(db, env.inputs@, st@),
                    st@ == stv,
                    stv[k as int] == d as u32,
                    x <= w,
                    cd@.len() == c0 + x,
                    svals_ok(env.ctx@),
                    forall|j: int| 0 <= j < c0 ==> cd@[j] == env.ctx@[j],
                    forall|j: int| c0 <= j < c0 + x ==> sval_ok(#[trigger] cd@[j]),
                    forall|j: int| c0 <= j < c0 + x && pos@[j - c0] ==> (#[trigger] cd@[j])@ == env_row(db, env, stv)[j],
                decreases w - x,
            {
                if pos[x] {
                    let v = match read_col(env, &st, c0 + x, Ghost(db)) {
                        Some(v) => v,
                        None => { return None; },
                    };
                    cd.push(v);
                } else {
                    cd.push(SVal::Null);
                }
                x = x + 1;
            }
            proof {
                assert forall|j: int| 0 <= j < cd@.len() implies sval_ok(#[trigger] cd@[j]) by {
                    if j < c0 { assert(sval_ok(env.ctx@[j])); }
                }
                let r = pos_reads(c0 as nat, pos@);
                assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] gid_of(*mode, k, tup) == d as int implies
                    env_agree(env_row(db, env, tup), svals_view(cd@), r) by {
                    assert forall|kk: int| 0 <= kk < env.inputs@.len() implies (#[trigger] tup[kk] == NULL_ID || tup[kk] < input_len(db, &env.inputs@[kk])) by {
                        assert(tup[kk] < input_len(db, &env.inputs@[kk]));
                    }
                    assert(tuple_ok(db, env.inputs@, tup));
                    crate::agent::relations::inputs_and_tuples::lemma_tuple_row_k(db, env.inputs@, tup, env.inputs@.len());
                    let row = env_row(db, env, tup);
                    let y = svals_view(cd@);
                    assert(row.len() == c0 + w) by {
                        assert(svals_view(env.ctx@).len() == c0);
                    }
                    assert forall|j: int| 0 <= j < row.len() && col_read_ok(j as nat, r) implies #[trigger] row[j] == y[j] by {
                        if j < c0 {
                            assert(row[j] == svals_view(env.ctx@)[j]);
                        } else {
                            assert(pos@[j - c0]);
                            assert(env.posmap@[j - c0].0 == k);
                            assert(tup[k as int] == d as u32);
                            lemma_env_same_col(db, env, stv, tup, j);
                            assert(y[j] == cd@[j]@);
                        }
                    }
                }
            }
            Some(cd)
        },
        GMode::Codes(_) => {
            let mut x: usize = 0;
            while x < w
                invariant
                    c0 == env.ctx@.len(),
                    w == env.posmap@.len(),
                    x <= w,
                    cd@.len() == c0 + x,
                    svals_ok(env.ctx@),
                    forall|j: int| 0 <= j < c0 ==> cd@[j] == env.ctx@[j],
                    forall|j: int| c0 <= j < c0 + x ==> sval_ok(#[trigger] cd@[j]),
                decreases w - x,
            {
                cd.push(SVal::Null);
                x = x + 1;
            }
            proof {
                assert forall|j: int| 0 <= j < cd@.len() implies sval_ok(#[trigger] cd@[j]) by {
                    if j < c0 { assert(sval_ok(env.ctx@[j])); }
                }
            }
            Some(cd)
        },
    }
}

/// The context of dictionary entry `d` at position `c0 + i0`.
fn code_ctx<'a, 'b>(env: &Env<'a, 'b>, cd: Vec<SVal<'a>>, i0: usize, offs: &'static [u32], bytes: &'static [u8], d: usize)
    -> (r: Vec<SVal<'a>>)
    requires
        svals_ok(cd@),
        cd@.len() == env.ctx@.len() + env.posmap@.len(),
        i0 < env.posmap@.len(),
        env.ctx@.len() + env.posmap@.len() <= usize::MAX,
        d + 1 < offs@.len(),
        offs@[d as int] <= offs@[d as int + 1] <= bytes@.len(),
    ensures
        svals_ok(r@),
        r@.len() == cd@.len(),
        forall|j: int| 0 <= j < r@.len() && j != env.ctx@.len() + i0 ==> r@[j] == cd@[j],
        r@[env.ctx@.len() + i0]@ == Val::Text(bytes@.subrange(offs@[d as int] as int, offs@[d as int + 1] as int)),
{
    let _bl = bytes.len();
    let lo = offs[d];
    let hi = offs[d + 1];
    let v: SVal<'static> = SVal::Text(slice_subrange(bytes, lo as usize, hi as usize));
    let mut r = cd;
    let at = env.ctx.len() + i0;
    r.set(at, v);
    proof {
        assert forall|j: int| 0 <= j < r@.len() implies sval_ok(#[trigger] r@[j]) by {
            if j != at as int { assert(sval_ok(cd@[j])); }
        }
    }
    r
}

/// The one input `k` whose positions the marked positions are: `(k, number marked, first marked)`.
fn corr_input<'a, 'b>(env: &Env<'a, 'b>, pos: &Vec<bool>, Ghost(db): Ghost<Database>) -> (r: Option<(usize, usize, usize)>)
    requires
        env_ok(env, db),
        pos@.len() == env.posmap@.len(),
    ensures
        r matches Some((k, np, i0)) ==> k < env.inputs@.len() && np >= 1 && i0 < pos@.len() && pos@[i0 as int]
            && pos_in(env, pos@, k)
            && (np == 1 ==> forall|x: int| 0 <= x < pos@.len() && #[trigger] pos@[x] ==> x == i0),
{
    let w = env.posmap.len();
    let n = env.inputs.len();
    proof { assert(posmap_ok(env.posmap@, env.inputs@)); }
    let mut k: usize = n;
    let mut np: usize = 0;
    let mut i0: usize = 0;
    let mut x: usize = 0;
    while x < w
        invariant
            w == env.posmap@.len(),
            n == env.inputs@.len(),
            posmap_ok(env.posmap@, env.inputs@),
            pos@.len() == w,
            x <= w,
            np <= x,
            np > 0 ==> k < n && i0 < x && pos@[i0 as int],
            np == 0 ==> k == n,
            np == 0 ==> forall|y: int| 0 <= y < x ==> !#[trigger] pos@[y],
            forall|y: int| 0 <= y < x && #[trigger] pos@[y] ==> env.posmap@[y].0 == k,
            np == 1 ==> forall|y: int| 0 <= y < x && #[trigger] pos@[y] ==> y == i0,
        decreases w - x,
    {
        if pos[x] {
            let kx = env.posmap[x].0;
            if np == 0 {
                k = kx;
                i0 = x;
            } else if kx != k {
                return None;
            }
            np = np + 1;
        }
        x = x + 1;
    }
    if np == 0 {
        return None;
    }
    Some((k, np, i0))
}

pub open spec fn groups_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pos: Seq<bool>, mode: GMode, g: nat,
    dict: Option<(&'static [u32], &'static [u8])>, k: usize, i0: usize, t: usize, col: usize) -> bool {
    &&& mode is Id ==> g == input_len(db, &env.inputs@[k as int])
    &&& mode matches GMode::Codes(cs) ==> (dict matches Some(dc) && dict_ok(db, env, pos, k, i0, cs, dc.0, dc.1, t, col)
            && g + 1 == dc.0@.len())
}

/// The groups of the rows of input `k` (`None`: too many, or no supported grouping).
fn memo_groups<'a, 'b>(env: &Env<'a, 'b>, pos: &Vec<bool>, k: usize, np: usize, i0: usize, Ghost(db): Ghost<Database>)
    -> (r: Option<(GMode, usize, Option<(&'static [u32], &'static [u8])>, Ghost<usize>, Ghost<usize>)>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        i0 < pos@.len(),
        pos@[i0 as int],
        pos_in(env, pos@, k),
        np == 1 ==> forall|x: int| 0 <= x < pos@.len() && #[trigger] pos@[x] ==> x == i0,
    ensures
        r matches Some((mode, g, dict, gt, gc)) ==> 1 <= g <= MEMO_MAX
            && groups_ok(db, env, pos@, mode, g as nat, dict, k, i0, gt@, gc@),
{
    hide(tcol_wf);
    let len = input_len_exec(env, k, Ghost(db));
    if len <= MEMO_MAX {
        if len == 0 {
            return None;
        }
        return Some((GMode::Id, len, None, Ghost(0usize), Ghost(0usize)));
    }
    if np != 1 {
        return None;
    }
    proof { assert(posmap_ok(env.posmap@, env.inputs@)); }
    let col = env.posmap[i0].1;
    match &env.inputs[k] {
        Input::Base(t) => {
            let t = *t;
            proof {
                assert(input_wf(db, &env.inputs@[k as int]));
                assert(env.posmap@[i0 as int].0 == k);
                assert(col < input_width(&env.inputs@[k as int]));
                assert(table_ok(env.tabs, db, t as int));
                assert(len > 0);
            }
            match &env.tabs.cols[t][col] {
                TCol::Dict { codes, offs, bytes } => {
                    proof {
                        assert(tcol_wf(env.tabs.cols@[t as int][col as int], env.tabs.rows@[t as int] as int));
                        assert(codes@.len() == env.tabs.rows@[t as int] && 1 <= offs@.len()
                            && (forall|d: int| 0 <= d < offs@.len() - 1 ==> #[trigger] offs@[d] <= offs@[d + 1] <= bytes@.len())
                            && (forall|r: int| 0 <= r < codes@.len() ==> (#[trigger] codes@[r] as int) < offs@.len() - 1)) by {
                            reveal(tcol_wf);
                        }
                    }
                    let nd = offs.len() - 1;
                    if nd > MEMO_MAX || nd == 0 {
                        return None;
                    }
                    proof {
                        let tc = env.tabs.cols@[t as int][col as int];
                        assert(tcol_wf(tc, env.tabs.rows@[t as int] as int));
                        assert forall|r: int| 0 <= r < codes@.len() implies #[trigger] db.tables[t as int][r][col as int]
                            == Val::Text(bytes@.subrange(offs@[codes@[r] as int] as int, offs@[codes@[r] as int + 1] as int)) by {
                            assert(db.tables[t as int][r][col as int] == tcol_value(tc, r));
                        }
                        assert(dict_ok(db, env, pos@, k, i0, *codes, *offs, *bytes, t, col));
                    }
                    Some((GMode::Codes(*codes), nd, Some((*offs, *bytes)), Ghost(t), Ghost(col)))
                },
                _ => None,
            }
        },
        _ => None,
    }
}

/// The value of the scalar subquery `q` in the context of group `d`, which is its value in every full tuple of the
/// group (`None`: not evaluated, or not a scalar).
#[verifier::spinoff_prover]
fn group_scalar<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, q: &'a EQuery, pos: &Vec<bool>,
    mode: &GMode, dict: Option<(&'static [u32], &'static [u8])>, k: usize, i0: usize, d: usize, g: usize,
    Ghost(gt): Ghost<usize>, Ghost(gc): Ghost<usize>, Ghost(db): Ghost<Database>) -> (r: Option<SVal<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        env.ctx@.len() + env.posmap@.len() <= usize::MAX,
        k < env.inputs@.len(),
        i0 < pos@.len(),
        pos_in(env, pos@, k),
        *mode is Codes ==> forall|x: int| 0 <= x < pos@.len() && #[trigger] pos@[x] ==> x == i0,
        groups_ok(db, env, pos@, *mode, g as nat, dict, k, i0, gt, gc),
        d < g,
        query_reads(view_query(*q), pos_reads(env.ctx@.len() as nat, pos@)),
    ensures
        r matches Some(c) ==> forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] gid_of(*mode, k, tup) == d as int ==>
            eval_expr(db, env_row(db, env, tup), Expr::Subquery(Box::new(view_query(*q)))) == Ok::<Val, SqlError>(c@),
    decreases fuel, 0nat,
{
    if fuel == 0 {
        return None;
    }
    let cd = group_ctx(env, pos, mode, k, d, i0, Ghost(db))?;
    let cd = match mode {
        GMode::Id => cd,
        GMode::Codes(cs) => match dict {
            Some((offs, bytes)) => {
                proof {
                    assert(dict_ok(db, env, pos@, k, i0, *cs, offs, bytes, gt, gc));
                    assert(d + 1 < offs@.len());
                    assert(offs@[d as int] <= offs@[d as int + 1] <= bytes@.len());
                }
                let cd2 = code_ctx(env, cd, i0, offs, bytes, d);
                proof {
                    lemma_code_group(db, env, pos@, k, i0, *cs, offs, bytes, gt, gc, d as int, cd2@);
                }
                cd2
            },
            None => { return None; },
        },
    };
    let m = eval_q(fuel - 1, q, &cd, env.tabs, workers, dispatch, Ghost(db))?;
    let c = scalar_of(&m)?;
    proof {
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] gid_of(*mode, k, tup) == d as int implies
            eval_expr(db, env_row(db, env, tup), Expr::Subquery(Box::new(view_query(*q)))) == Ok::<Val, SqlError>(c@) by {
            lemma_group_scalar(db, env, pos@, *mode, k, d as int, cd@, view_query(*q), &m, c, tup);
        }
    }
    Some(c)
}

/// The plan of `a op (q)` (`(q) op a` when `flip`) with `q` correlated to the positions of one input only: `MemoCmp`
/// (`Plain` when the shape, the groups or a group's scalar do not fit).
pub fn plan_memo_cmp<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, op: CmpOp, a: &'a EExpr,
    q: &'a EQuery, flip: bool, cls: &Vec<VClass>, Ghost(db): Ghost<Database>, Ghost(p): Ghost<Pred>) -> (r: SubEntry<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        p == cmp_view(op, view_expr(*a), view_query(*q), flip),
    ensures
        sub_entry_ok(db, env, p, r),
        entry_total(db, env, p, r),
    decreases fuel, 1nat,
{
    if fuel == 0 {
        return SubEntry::Plain;
    }
    let info = match total_info(cls, a) {
        Some(i) => i,
        None => { return SubEntry::Plain; },
    };
    let c0 = env.ctx.len();
    let w = env.posmap.len();
    if c0 > usize::MAX - w {
        return SubEntry::Plain;
    }
    let hi = c0 + w;
    // The positions of the block's row the subquery reads, all of one input `k`.
    let mut pos = crate::agent::relations::tuple_lists::bools(w, false);
    col_query(q, c0, &mut pos);
    let (k, np, i0) = match corr_input(env, &pos, Ghost(db)) {
        Some(x) => x,
        None => { return SubEntry::Plain; },
    };
    // The subquery reads only the context and the marked positions.
    let mut allow: Vec<bool> = Vec::with_capacity(hi);
    let mut y: usize = 0;
    while y < hi
        invariant
            hi == c0 + w,
            pos@.len() == w,
            y <= hi,
            allow@.len() == y,
            forall|j: int| 0 <= j < y ==> #[trigger] allow@[j] == (j < c0 || pos@[j - c0]),
        decreases hi - y,
    {
        allow.push(y < c0 || pos[y - c0]);
        y = y + 1;
    }
    let ghost rd = pos_reads(c0 as nat, pos@);
    proof {
        assert forall|j: int| 0 <= j < allow@.len() implies #[trigger] allow@[j] == (rd.ctx)(j as nat) by {}
        assert(allow_ok(allow@, rd));
    }
    if !query_rd(q, &allow, Ghost(rd)) {
        return SubEntry::Plain;
    }
    let (mode, g, dict, gt, gc) = match memo_groups(env, &pos, k, np, i0, Ghost(db)) {
        Some(x) => x,
        None => { return SubEntry::Plain; },
    };
    let mut vals: Vec<SVal<'a>> = Vec::with_capacity(g);
    let mut d: usize = 0;
    while d < g
        invariant
            1 <= workers <= MAX_WORKERS,
            env_ok(env, db),
            c0 == env.ctx@.len(),
            w == env.posmap@.len(),
            c0 + w <= usize::MAX,
            forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
            p == cmp_view(op, view_expr(*a), view_query(*q), flip),
            expr_info(db.schema, cls@, view_expr(*a)) == Some(info),
            info.errs is Never,
            k < env.inputs@.len(),
            i0 < pos@.len(),
            pos_in(env, pos@, k),
            mode is Codes ==> forall|x: int| 0 <= x < pos@.len() && #[trigger] pos@[x] ==> x == i0,
            groups_ok(db, env, pos@, mode, g as nat, dict, k, i0, gt@, gc@),
            query_reads(view_query(*q), rd),
            rd == pos_reads(c0 as nat, pos@),
            d <= g,
            vals@.len() == d,
            forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && 0 <= #[trigger] gid_of(mode, k, tup) < d ==>
                memo_tuple_ok(db, env, p, op, *a, flip, vals@[gid_of(mode, k, tup)], tup),
        decreases g - d,
    {
        proof {
            if mode is Codes {
                let dc = dict->Some_0;
                assert(dict_ok(db, env, pos@, k, i0, mode->Codes_0, dc.0, dc.1, gt@, gc@));
            }
        }
        let c = match group_scalar(fuel, env, workers, dispatch, q, &pos, &mode, dict, k, i0, d, g, gt, gc, Ghost(db)) {
            Some(c) => c,
            None => { return SubEntry::Plain; },
        };
        let cc = match const_class_exec(&to_eval(c)) {
            Some(cc) => cc,
            None => { return SubEntry::Plain; },
        };
        let okc = if flip { comparable_exec(cc.kind, info.cls.kind) } else { comparable_exec(info.cls.kind, cc.kind) };
        if !okc {
            return SubEntry::Plain;
        }
        proof {
            lemma_const_class(c@);
            assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] gid_of(mode, k, tup) == d as int implies
                memo_tuple_ok(db, env, p, op, *a, flip, c, tup) by {
                lemma_cmp_tuple(db, env_row(db, env, tup), cls@, op, *a, view_query(*q), flip, info, c, cc);
            }
        }
        let ghost v0 = vals@;
        vals.push(c);
        proof {
            assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && 0 <= #[trigger] gid_of(mode, k, tup) < d + 1 implies
                memo_tuple_ok(db, env, p, op, *a, flip, vals@[gid_of(mode, k, tup)], tup) by {
                if gid_of(mode, k, tup) < d {
                    assert(vals@[gid_of(mode, k, tup)] == v0[gid_of(mode, k, tup)]);
                }
            }
        }
        d = d + 1;
    }
    let mm = Memo { k, mode, vals };
    proof {
        assert(memo_wf(db, env, mm)) by {
            match mode {
                GMode::Id => {},
                GMode::Codes(cs) => {
                    let dc = dict->Some_0;
                    assert(dict_ok(db, env, pos@, k, i0, cs, dc.0, dc.1, gt@, gc@));
                    assert(input_len(db, &env.inputs@[k as int]) == db.tables[gt@ as int].len());
                },
            }
        }
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] memo_tuple_ok(db, env, p, op, *a, flip, mm.vals@[gid_of(mm.mode, mm.k, tup)], tup) by {
            lemma_gid_range(db, env, mm.mode, mm.k, mm.vals@.len(), tup);
        }
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] cmp_const_ok(db, env_row(db, env, tup), p, op, *a, mm.vals@[gid_of(mm.mode, mm.k, tup)], flip) by {
            assert(memo_tuple_ok(db, env, p, op, *a, flip, mm.vals@[gid_of(mm.mode, mm.k, tup)], tup));
        }
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] eval_pred(db, env_row(db, env, tup), p) is Ok by {
            assert(memo_tuple_ok(db, env, p, op, *a, flip, mm.vals@[gid_of(mm.mode, mm.k, tup)], tup));
        }
    }
    SubEntry::MemoCmp { op, e: a, flip, mm }
}

} // verus!
