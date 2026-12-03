//! SELECT lists over a tuple list: every expression evaluated per tuple into a materialized relation, compiled
//! integer and numeric columns evaluated on worker tasks, and the link of the result to SQLSpec's projection.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::exec::relational::domain::project_results;
use crate::engine_link::bag::lemma_bag_contains;
use crate::engine_link::ops::{project_op, lemma_eval_op};
use crate::engine_link::congruence::lemma_project_bag;
use crate::bridge::collect::lemma_collect_all;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::filled;
use crate::agent::relations::inputs_and_tuples::{
    RowSet, src_tuple, Env, env_row, NULL_ID, env_ok, rowset_wf, full_tuple, tuple_ok, input_len, MRel, mrel_wf,
    mrel_rows, mrel_row, bag_ok, src_rows
};
use crate::agent::expressions::compiled_expressions::{NExpr, NTy, nx_spec, nval, nx_wf, nx_eval, compiled, compile_num};
use crate::agent::values::sql_values::{SVal, sval_ok, svals_view, svals_ok};
use crate::agent::relations::tuple_lists::{ids_len_ok, ids_tuple, load_tuple, ids_same, copy_id_lists};
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_chunk};
use crate::agent::expressions::row_evaluation::{ev_expr, ev_exprs};
use crate::agent::relations::sources::{lemma_exprs_each, rows_to_mrel};

verus! {

pub fn tuple_at(rs: &RowSet, r: usize, buf: &mut Vec<u32>)
    requires
        old(buf)@.len() == rs.ids@.len(),
        forall|k: int| 0 <= k < rs.ids@.len() ==> r < (#[trigger] rs.ids@[k])@.len(),
    ensures
        final(buf)@ == src_tuple(rs, r as int),
{
    let m = rs.ids.len();
    let mut k: usize = 0;
    while k < m
        invariant
            m == rs.ids@.len(),
            k <= m,
            buf@.len() == m,
            forall|j: int| 0 <= j < m ==> r < (#[trigger] rs.ids@[j])@.len(),
            forall|j: int| 0 <= j < k ==> buf@[j] == #[trigger] rs.ids@[j]@[r as int],
        decreases m - k,
    {
        let id = rs.ids[k][r];
        buf.set(k, id);
        k = k + 1;
    }
    proof {
        assert(buf@ =~= src_tuple(rs, r as int));
    }
}

/// Smallest tuple list whose SELECT list runs its compiled expressions on worker tasks.
pub const PAR_MIN_ROWS: usize = 0x8000;

/// Smallest chunk of one projection task.
pub const PAR_CHUNK: usize = 0x2000;

pub open spec fn nx_cell<'s>(ne: NExpr, ty: NTy, tup: Seq<u32>, v: SVal<'s>) -> bool {
    &&& nx_spec(ne, tup) is Some
    &&& v@ == nval(ty, nx_spec(ne, tup)->Some_0)
}

pub open spec fn col_ok<'a, 'b, 's>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, e: Expr, col: Seq<SVal<'s>>) -> bool {
    &&& col.len() == rs.n
    &&& forall|i: int| 0 <= i < rs.n ==>
            eval_expr(db, env_row(db, env, src_tuple(rs, i)), e) == Ok::<Val, SqlError>((#[trigger] col[i])@) && sval_ok(col[i])
}

/// `compiled_expressions::nval`, executable (`None`: an integer outside `i64`).
pub fn nval_sval(ty: NTy, c: i128) -> (r: Option<SVal<'static>>)
    ensures r matches Some(v) ==> v@ == nval(ty, c as int),
    no_unwind
{
    match ty {
        NTy::Int => {
            if -0x8000_0000_0000_0000i128 <= c && c <= 0x7fff_ffff_ffff_ffffi128 {
                Some(SVal::Int(c as i64))
            } else {
                None
            }
        },
        NTy::Num(s) => Some(SVal::Num(c, s)),
    }
}

/// The compiled tree's values on tuples `lo .. hi` of the id lists, into `out[0 .. hi - lo]` (`false`: some tuple
/// has no value).
pub fn proj_chunk(ne: &NExpr, ty: NTy, ids: &Vec<Vec<u32>>, n: usize, lo: usize, hi: usize, tup: &mut Vec<u32>,
    out: &mut Vec<SVal<'static>>) -> (ok: bool)
    requires
        nx_wf(*ne),
        ids_len_ok(ids@, n as int),
        lo <= hi <= n,
        old(tup)@.len() == ids@.len(),
        old(out)@.len() == hi - lo,
    ensures
        final(out)@.len() == hi - lo,
        ok ==> forall|i: int| 0 <= i < hi - lo ==> nx_cell(*ne, ty, ids_tuple(ids@, lo + i), #[trigger] final(out)@[i]),
    no_unwind
{
    let mut r: usize = lo;
    while r < hi
        invariant
            nx_wf(*ne),
            ids_len_ok(ids@, n as int),
            lo <= r <= hi,
            hi <= n,
            tup@.len() == ids@.len(),
            out@.len() == hi - lo,
            forall|i: int| 0 <= i < r - lo ==> nx_cell(*ne, ty, ids_tuple(ids@, lo + i), #[trigger] out@[i]),
        decreases hi - r,
    {
        load_tuple(ids, r, tup, Ghost(n as int));
        let c = match nx_eval(ne, tup) {
            Some(c) => c,
            None => { return false; },
        };
        let v = match nval_sval(ty, c) {
            Some(v) => v,
            None => { return false; },
        };
        out[r - lo] = v;
        proof {
            assert(ids_tuple(ids@, lo + (r - lo)) == tup@);
        }
        r = r + 1;
    }
    true
}

/// One projection task: a compiled expression's values on tuples `lo .. hi` of the shared id lists.
pub struct ProjTask {
    pub ne: Arc<NExpr>,
    pub ty: NTy,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub tup: Vec<u32>,
    pub out: Vec<SVal<'static>>,
}

impl WorkerTask for ProjTask {
    type Output = (Vec<SVal<'static>>, bool);

    open spec fn pre(&self) -> bool {
        &&& nx_wf(*self.ne)
        &&& ids_len_ok((*self.ids)@, self.n as int)
        &&& self.lo <= self.hi <= self.n
        &&& self.tup@.len() == (*self.ids)@.len()
        &&& self.out@.len() == self.hi - self.lo
    }

    open spec fn post(&self, out: (Vec<SVal<'static>>, bool)) -> bool {
        out.1 ==> out.0@.len() == self.hi - self.lo
            && forall|i: int| 0 <= i < self.hi - self.lo ==>
                nx_cell(*self.ne, self.ty, ids_tuple((*self.ids)@, self.lo + i), #[trigger] out.0@[i])
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<SVal<'static>>, bool)) {
        let ProjTask { ne, ty, ids, n, lo, hi, tup, out } = self;
        let mut tup = tup;
        let mut out = out;
        let ner: &NExpr = &*ne;
        let idr: &Vec<Vec<u32>> = &*ids;
        let ok = proj_chunk(ner, ty, idr, n, lo, hi, &mut tup, &mut out);
        (out, ok)
    }
}

/// A compiled expression's values on every tuple of the shared id lists, on up to `workers` tasks (`None`: some
/// tuple has no value, or a join failed).
pub fn par_col<'a>(ne: NExpr, ty: NTy, ids: Arc<Vec<Vec<u32>>>, n: usize, workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<Vec<SVal<'a>>>)
    requires
        nx_wf(ne),
        ids_len_ok((*ids)@, n as int),
        2 <= workers <= MAX_WORKERS,
        n >= 2 * PAR_CHUNK,
    ensures
        r matches Some(col) ==> col@.len() == n
            && forall|i: int| 0 <= i < n ==> nx_cell(ne, ty, ids_tuple((*ids)@, i), #[trigger] col@[i]),
{
    let ghost gne = ne;
    let ghost gids = (*ids)@;
    let mut nt = n / PAR_CHUNK;
    if nt > workers {
        nt = workers;
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1;
    }
    let idr: &Vec<Vec<u32>> = &*ids;
    let m = idr.len();
    let shared_ne = Arc::new(ne);
    let mut tasks: Vec<ProjTask> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while i < nt
        invariant
            2 <= nt <= MAX_WORKERS,
            size * nt <= n,
            i <= nt,
            *shared_ne == gne,
            nx_wf(gne),
            (*ids)@ == gids,
            ids_len_ok(gids, n as int),
            m == gids.len(),
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> (#[trigger] tasks@[q]).pre() && *tasks@[q].ne == gne && tasks@[q].ty == ty
                && (*tasks@[q].ids)@ == gids && tasks@[q].lo as int == chunk_lo(q, size as int, nt as int, n as int)
                && tasks@[q].hi as int == chunk_lo(q + 1, size as int, nt as int, n as int),
        decreases nt - i,
    {
        proof {
            lemma_chunk(i as int, size as int, nt as int, n as int);
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
        }
        let lo = i * size;
        let hi = if i + 1 == nt { n } else { lo + size };
        let tup = filled(m, 0u32);
        let out: Vec<SVal<'static>> = filled(hi - lo, SVal::Null);
        let t = ProjTask { ne: shared_ne.clone(), ty, ids: ids.clone(), n, lo, hi, tup, out };
        tasks.push(t);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut col: Vec<SVal<'a>> = Vec::with_capacity(n);
    let mut q: usize = 0;
    while q < nt
        invariant
            2 <= nt <= MAX_WORKERS,
            size * nt <= n,
            q <= nt,
            outs@.len() == nt,
            ts.len() == nt,
            forall|j: int| 0 <= j < nt ==> (#[trigger] ts[j]).post(outs@[j]) && *ts[j].ne == gne && ts[j].ty == ty
                && (*ts[j].ids)@ == gids && ts[j].lo as int == chunk_lo(j, size as int, nt as int, n as int)
                && ts[j].hi as int == chunk_lo(j + 1, size as int, nt as int, n as int),
            col@.len() == chunk_lo(q as int, size as int, nt as int, n as int),
            forall|x: int| 0 <= x < col@.len() ==> nx_cell(gne, ty, ids_tuple(gids, x), #[trigger] col@[x]),
        decreases nt - q,
    {
        proof {
            lemma_chunk(q as int, size as int, nt as int, n as int);
        }
        let ok = outs[q].1;
        if !ok {
            return None;
        }
        let o: &Vec<SVal<'static>> = &outs[q].0;
        let ghost lo = ts[q as int].lo as int;
        let ghost hi = ts[q as int].hi as int;
        let len = o.len();
        proof {
            assert(ts[q as int].post(outs@[q as int]));
            assert(len == hi - lo);
        }
        let mut t: usize = 0;
        while t < len
            invariant
                len == hi - lo,
                o@.len() == len,
                0 <= lo <= hi,
                t <= len,
                col@.len() == lo + t,
                forall|i: int| 0 <= i < hi - lo ==> nx_cell(gne, ty, ids_tuple(gids, lo + i), #[trigger] o@[i]),
                forall|x: int| 0 <= x < col@.len() ==> nx_cell(gne, ty, ids_tuple(gids, x), #[trigger] col@[x]),
            decreases len - t,
        {
            let ghost before = col@;
            col.push(o[t]);
            proof {
                assert forall|x: int| 0 <= x < col@.len() implies nx_cell(gne, ty, ids_tuple(gids, x), #[trigger] col@[x]) by {
                    if x < before.len() {
                        assert(col@[x] == before[x]);
                    } else {
                        assert(col@[x] == o@[t as int]);
                        assert(x == lo + t);
                        assert(nx_cell(gne, ty, ids_tuple(gids, lo + t), o@[t as int]));
                    }
                }
            }
            t = t + 1;
        }
        q = q + 1;
    }
    Some(col)
}

pub fn all_full(rs: &RowSet) -> (b: bool)
    requires
        forall|k: int| 0 <= k < rs.ids@.len() ==> (#[trigger] rs.ids@[k])@.len() == rs.n,
    ensures
        b ==> forall|k: int, r: int| 0 <= k < rs.ids@.len() && 0 <= r < rs.n ==> #[trigger] rs.ids@[k]@[r] != NULL_ID,
{
    let m = rs.ids.len();
    let n = rs.n;
    let mut k: usize = 0;
    while k < m
        invariant
            m == rs.ids@.len(),
            n == rs.n,
            k <= m,
            forall|j: int| 0 <= j < m ==> (#[trigger] rs.ids@[j])@.len() == n,
            forall|j: int, r: int| 0 <= j < k && 0 <= r < n ==> #[trigger] rs.ids@[j]@[r] != NULL_ID,
        decreases m - k,
    {
        let l = &rs.ids[k];
        let mut r: usize = 0;
        while r < n
            invariant
                l@ == rs.ids@[k as int]@,
                l@.len() == n,
                r <= n,
                forall|x: int| 0 <= x < r ==> #[trigger] l@[x] != NULL_ID,
            decreases n - r,
        {
            if l[r] == NULL_ID {
                return false;
            }
            r = r + 1;
        }
        proof {
            assert forall|j: int, r: int| 0 <= j < k + 1 && 0 <= r < n implies #[trigger] rs.ids@[j]@[r] != NULL_ID by {
                if j == k {
                    assert(l@[r] != NULL_ID);
                }
            }
        }
        k = k + 1;
    }
    true
}

pub fn serial_col<'a, 'b>(e: &'a EExpr, env: &Env<'a, 'b>, rs: &RowSet, tup: &mut Vec<u32>, Ghost(db): Ghost<Database>)
    -> (r: Option<Vec<SVal<'a>>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        old(tup)@.len() == rs.ids@.len(),
    ensures
        final(tup)@.len() == rs.ids@.len(),
        r matches Some(col) ==> col_ok(db, env, rs, view_expr(*e), col@),
{
    let n = rs.n;
    let mut col: Vec<SVal<'a>> = Vec::with_capacity(n);
    let mut r: usize = 0;
    while r < n
        invariant
            env_ok(env, db),
            rowset_wf(db, env.inputs@, rs),
            n == rs.n,
            r <= n,
            tup@.len() == rs.ids@.len(),
            col@.len() == r,
            forall|i: int| 0 <= i < r ==> eval_expr(db, env_row(db, env, src_tuple(rs, i)), view_expr(*e))
                == Ok::<Val, SqlError>((#[trigger] col@[i])@) && sval_ok(col@[i]),
        decreases n - r,
    {
        tuple_at(rs, r, tup);
        let v = ev_expr(e, env, tup, Ghost(db))?;
        col.push(v);
        r = r + 1;
    }
    Some(col)
}

pub proof fn lemma_shared_tuple<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, sh: Seq<Vec<u32>>, i: int)
    requires
        rowset_wf(db, env.inputs@, rs),
        ids_same(sh, rs.ids@),
        0 <= i < rs.n,
        forall|k: int, r: int| 0 <= k < rs.ids@.len() && 0 <= r < rs.n ==> #[trigger] rs.ids@[k]@[r] != NULL_ID,
    ensures
        ids_tuple(sh, i) == src_tuple(rs, i),
        full_tuple(db, env.inputs@, src_tuple(rs, i)),
{
    assert forall|k: int| 0 <= k < sh.len() implies #[trigger] ids_tuple(sh, i)[k] == src_tuple(rs, i)[k] by {
        assert(sh[k]@ == rs.ids@[k]@);
    }
    assert(ids_tuple(sh, i) =~= src_tuple(rs, i));
    let tup = src_tuple(rs, i);
    assert(tuple_ok(db, env.inputs@, tup));
    assert forall|k: int| 0 <= k < env.inputs@.len() implies #[trigger] tup[k] < input_len(db, &env.inputs@[k]) by {
        assert(tup[k] == rs.ids@[k]@[i]);
        assert(rs.ids@[k]@[i] != NULL_ID);
    }
}

pub proof fn lemma_par_col_ok<'a, 'b, 's>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, sh: Seq<Vec<u32>>, e: Expr, ne: NExpr,
    ty: NTy, col: Seq<SVal<'s>>)
    requires
        rowset_wf(db, env.inputs@, rs),
        ids_same(sh, rs.ids@),
        forall|k: int, r: int| 0 <= k < rs.ids@.len() && 0 <= r < rs.n ==> #[trigger] rs.ids@[k]@[r] != NULL_ID,
        compiled(db, env, e, ne, ty),
        col.len() == rs.n,
        forall|i: int| 0 <= i < rs.n ==> nx_cell(ne, ty, ids_tuple(sh, i), #[trigger] col[i]),
    ensures
        col_ok(db, env, rs, e, col),
{
    assert forall|i: int| 0 <= i < rs.n implies
        eval_expr(db, env_row(db, env, src_tuple(rs, i)), e) == Ok::<Val, SqlError>((#[trigger] col[i])@) && sval_ok(col[i]) by {
        lemma_shared_tuple(db, env, rs, sh, i);
        let tup = src_tuple(rs, i);
        assert(nx_cell(ne, ty, ids_tuple(sh, i), col[i]));
        assert(nx_spec(ne, tup) is Some);
        assert(eval_expr(db, env_row(db, env, tup), e) == Ok::<Val, SqlError>(nval(ty, nx_spec(ne, tup)->Some_0)));
    }
}

/// The SELECT list over a large list of full tuples: compiled integer/numeric expressions on worker tasks, the
/// others on the calling thread, built column by column (`None`: not this path).
pub fn project_par<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, exprs: &'a Vec<EExpr>, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == exprs@.len() && m.len == rs.n
            && forall|i: int| 0 <= i < rs.n ==> eval_exprs(db, env_row(db, env, src_tuple(rs, i)), view_exprs(exprs@))
                == Ok::<Row, SqlError>(#[trigger] mrel_rows(&m)[i]),
{
    let n = rs.n;
    if workers < 2 || n < PAR_MIN_ROWS || n >= NULL_ID as usize {
        return None;
    }
    if !all_full(rs) {
        return None;
    }
    let w = exprs.len();
    let m_in = rs.ids.len();
    let mut tup: Vec<u32> = filled(m_in, 0u32);
    let mut shared: Option<Arc<Vec<Vec<u32>>>> = None;
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::with_capacity(w);
    let mut j: usize = 0;
    while j < w
        invariant
            env_ok(env, db),
            rowset_wf(db, env.inputs@, rs),
            2 <= workers <= MAX_WORKERS,
            n == rs.n,
            PAR_MIN_ROWS <= n < NULL_ID,
            w == exprs@.len(),
            tup@.len() == rs.ids@.len(),
            forall|k: int, r: int| 0 <= k < rs.ids@.len() && 0 <= r < rs.n ==> #[trigger] rs.ids@[k]@[r] != NULL_ID,
            shared matches Some(a) ==> ids_same((*a)@, rs.ids@),
            j <= w,
            cols@.len() == j,
            forall|x: int| 0 <= x < j ==> col_ok(db, env, rs, view_expr(exprs@[x]), #[trigger] cols@[x]@),
        decreases w - j,
    {
        let e = &exprs[j];
        let col = match compile_num(e, env, Ghost(db)) {
            Some((ne, ty)) => {
                let ghost gne = ne;
                let fresh = match &shared {
                    Some(_) => false,
                    None => true,
                };
                if fresh {
                    shared = Some(Arc::new(copy_id_lists(&rs.ids)));
                }
                let sh = match &shared {
                    Some(a) => a.clone(),
                    None => { return None; },
                };
                let ghost gsh = (*sh)@;
                proof {
                    assert(ids_same(gsh, rs.ids@));
                    assert forall|k: int| 0 <= k < gsh.len() implies (#[trigger] gsh[k])@.len() == n as int by {
                        assert(gsh[k]@ == rs.ids@[k]@);
                    }
                }
                match par_col(ne, ty, sh, n, workers, dispatch) {
                    Some(c) => {
                        proof {
                            lemma_par_col_ok(db, env, rs, gsh, view_expr(*e), gne, ty, c@);
                        }
                        c
                    },
                    None => serial_col(e, env, rs, &mut tup, Ghost(db))?,
                }
            },
            None => serial_col(e, env, rs, &mut tup, Ghost(db))?,
        };
        cols.push(col);
        j = j + 1;
    }
    let m = MRel { width: w, len: n, cols };
    proof {
        crate::exec::ast::lemma_view_exprs_index(exprs@);
        let ges = view_exprs(exprs@);
        assert forall|c: int| 0 <= c < w implies (#[trigger] m.cols@[c])@.len() == m.len by {
            assert(col_ok(db, env, rs, view_expr(exprs@[c]), m.cols@[c]@));
        }
        assert forall|c: int, i: int| 0 <= c < w && 0 <= i < n implies sval_ok(#[trigger] m.cols@[c]@[i]) by {
            assert(col_ok(db, env, rs, view_expr(exprs@[c]), m.cols@[c]@));
        }
        assert forall|i: int| 0 <= i < rs.n implies eval_exprs(db, env_row(db, env, src_tuple(rs, i)), view_exprs(exprs@))
            == Ok::<Row, SqlError>(#[trigger] mrel_rows(&m)[i]) by {
            let row = env_row(db, env, src_tuple(rs, i));
            let vals = mrel_row(&m, i);
            assert forall|c: int| 0 <= c < ges.len() implies #[trigger] eval_expr(db, row, ges[c]) == Ok::<Val, SqlError>(vals[c]) by {
                assert(ges[c] == view_expr(exprs@[c]));
                assert(col_ok(db, env, rs, view_expr(exprs@[c]), m.cols@[c]@));
                assert(m.cols@[c]@[i] == m.cols@[c]@[i]);
            }
            lemma_exprs_each(db, row, ges, vals);
            assert(mrel_rows(&m)[i] == vals);
        }
    }
    Some(m)
}

/// SELECT list over a source: one row of the expressions' values per tuple.
pub fn project_src<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, exprs: &'a Vec<EExpr>, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, rs)),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == exprs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::Project { exprs: view_exprs(exprs@), input: Box::new(input) }, mrel_rows(&m)),
{
    let ghost ctx = svals_view(env.ctx@);
    let ghost srows = src_rows(db, env.inputs@, rs);
    let ghost ges = view_exprs(exprs@);
    if let Some(m) = project_par(env, rs, exprs, workers, dispatch, Ghost(db)) {
        proof {
            let outs = mrel_rows(&m);
            assert forall|i: int| 0 <= i < srows.len() implies eval_exprs(db, ctx + srows[i], ges) == Ok::<Row, SqlError>(#[trigger] outs[i]) by {
                assert(env_row(db, env, src_tuple(rs, i)) == ctx + srows[i]);
            }
            lemma_project_link(db, ctx, input, srows, ges, outs);
        }
        return Some(m);
    }
    let w = exprs.len();
    let n = rs.n;
    if n >= NULL_ID as usize {
        return None;
    }
    let m_in = env.inputs.len();
    let mut tup: Vec<u32> = Vec::with_capacity(m_in);
    let mut k: usize = 0;
    while k < m_in
        invariant k <= m_in, tup@.len() == k,
        decreases m_in - k,
    {
        tup.push(0);
        k = k + 1;
    }
    let ghost mut outs: Seq<Row> = Seq::empty();
    let mut rows: Vec<Vec<SVal<'a>>> = Vec::with_capacity(n);
    let mut r: usize = 0;
    while r < n
        invariant
            env_ok(env, db),
            rowset_wf(db, env.inputs@, rs),
            n == rs.n,
            n < NULL_ID,
            w == exprs@.len(),
            ges == view_exprs(exprs@),
            srows == src_rows(db, env.inputs@, rs),
            ctx == svals_view(env.ctx@),
            tup@.len() == m_in,
            m_in == env.inputs@.len(),
            r <= n,
            rows@.len() == r,
            outs.len() == r,
            forall|i: int| 0 <= i < r ==> (#[trigger] rows@[i])@.len() == w,
            forall|i: int| 0 <= i < r ==> svals_ok((#[trigger] rows@[i])@),
            forall|i: int| 0 <= i < r ==> svals_view((#[trigger] rows@[i])@) == outs[i],
            forall|i: int| 0 <= i < r ==> eval_exprs(db, ctx + srows[i], ges) == Ok::<Row, SqlError>(#[trigger] outs[i]),
        decreases n - r,
    {
        tuple_at(rs, r, &mut tup);
        let vs = ev_exprs(exprs, env, &tup, Ghost(db))?;
        proof {
            assert(env_row(db, env, tup@) == ctx + srows[r as int]);
            outs = outs.push(svals_view(vs@));
        }
        rows.push(vs);
        r = r + 1;
    }
    let m = rows_to_mrel(rows, w, Ghost(outs));
    proof {
        lemma_project_link(db, ctx, input, srows, ges, outs);
    }
    Some(m)
}

pub proof fn lemma_project_link(db: Database, ctx: Row, input: Query, srows: Seq<Row>, ges: Seq<Expr>, outs: Seq<Row>)
    requires
        bag_ok(db, ctx, input, srows),
        outs.len() == srows.len(),
        forall|i: int| 0 <= i < srows.len() ==> eval_exprs(db, ctx + srows[i], ges) == Ok::<Row, SqlError>(#[trigger] outs[i]),
    ensures
        bag_ok(db, ctx, Query::Project { exprs: ges, input: Box::new(input) }, outs),
{
    hide(eval_query);
    hide(eval_exprs);
    let pr = project_results(db, ctx, srows, ges);
    assert forall|i: int| 0 <= i < pr.len() implies #[trigger] pr[i] == Ok::<Row, SqlError>(outs[i]) by {}
    lemma_collect_all(pr, outs);
    assert(project_op(db, ctx, srows, ges) == Ok::<Relation, SqlError>(outs));
    let canon = eval_query(db, ctx, input)->Ok_0;
    assert forall|i: int| 0 <= i < canon.len() implies #[trigger] project_results(db, ctx, canon, ges)[i] is Ok by {
        let j = lemma_bag_contains(srows, canon, i);
        assert(canon[i] == srows[j]);
        assert(project_results(db, ctx, canon, ges)[i] == eval_exprs(db, ctx + srows[j], ges));
        assert(eval_exprs(db, ctx + srows[j], ges) == Ok::<Row, SqlError>(outs[j]));
    }
    lemma_project_bag(db, ctx, canon, srows, ges, SqlError::TypeError);
    lemma_eval_op(db, ctx, Query::Project { exprs: ges, input: Box::new(input) });
}

} // verus!
