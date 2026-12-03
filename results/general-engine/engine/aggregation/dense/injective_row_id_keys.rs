//! Row-id keys without merging, for `dense_group_by::merged_out`. When every digit of a shape is read by an injective key
//! (`kinj`: a value digit of an integer, date or numeric key; or a row-id digit read by a key over a stored column
//! whose values are distinct on the table's rows, checked at run time: strictly increasing values, or pairwise
//! distinct values of a small table), distinct dense groups have distinct key rows (`lemma_kdec2_inj`), so the
//! entries of the exact list are already the merged groups (`lemma_mstate_id`): no key set, no hashing, and the key
//! columns are read entry by entry.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::aggregation::dense::dense_group_by::{
    Shape, KSrc, rads, ksv, shape_wf, kbind, KOut, KeyOut, kout_wf, vrad_of, keyout_wf, binds2, kb_of, kdec2,
    lemma_enc_dec, dec, ksrc_val, cmp_exact, mstate, lemma_exact_ent, scells, selk, listed, cells_at, lemma_s_single,
    cix, sacc, snn, dec_digit, keyval_exec, rad_ok, prodr
};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};

verus! {

/// Key `ks` (reading digit `x`) has distinct values on distinct digits.
pub open spec fn kinj(db: Database, sh: Shape, ks: KSrc) -> bool {
    let x = ks.dix as int;
    &&& 0 <= x < sh.keys@.len()
    &&& forall|d1: int, d2: int| 0 <= d1 < rads(sh)[x] && 0 <= d2 < rads(sh)[x] && d1 != d2 ==>
            #[trigger] ksv(db, ks.out, sh.knul@[x], rads(sh)[x], d1) != #[trigger] ksv(db, ks.out, sh.knul@[x], rads(sh)[x], d2)
}

pub open spec fn has_inj(db: Database, sh: Shape, ksrc: Seq<KSrc>, x: int) -> bool {
    exists|p: int| 0 <= p < ksrc.len() && (#[trigger] ksrc[p]).dix == x && kinj(db, sh, ksrc[p])
}

pub open spec fn digits_inj(db: Database, sh: Shape, ksrc: Seq<KSrc>) -> bool {
    forall|x: int| 0 <= x < sh.keys@.len() ==> #[trigger] has_inj(db, sh, ksrc, x)
}

/// The rows `0 .. vr` of a stored column have distinct values (`false`: not checked).
fn col_distinct(tb: &Tables, t: usize, c: usize, vr: usize, Ghost(db): Ghost<Database>) -> (r: bool)
    requires
        tables_ok(tb, db),
        t < crate::flat_tables::TABLE_COUNT,
        c < table_width(t as int),
        vr <= db.tables[t as int].len(),
    ensures
        r ==> forall|d1: int, d2: int| 0 <= d1 < vr && 0 <= d2 < vr && d1 != d2 ==>
            #[trigger] db.tables[t as int][d1][c as int] != #[trigger] db.tables[t as int][d2][c as int],
{
    if tb.rows[t] == 0 {
        return vr == 0;
    }
    proof {
        assert(table_ok(tb, db, t as int));
    }
    let col = &tb.cols[t][c];
    proof {
        assert(tcol_wf(*col, tb.rows@[t as int] as int));
    }
    match col {
        TCol::I32(v) => {
            let mut i: usize = 1;
            while i < vr
                invariant
                    1 <= i,
                    vr <= v@.len(),
                    forall|a: int, b: int| 0 <= a < b < i && b < vr ==> #[trigger] v@[a] < #[trigger] v@[b],
                decreases vr - i,
            {
                if v[i - 1] >= v[i] {
                    return false;
                }
                proof {
                    assert forall|a: int, b: int| 0 <= a < b < i + 1 && b < vr implies #[trigger] v@[a] < #[trigger] v@[b] by {
                        if b == i && a < i - 1 {
                            assert(v@[a] < v@[i - 1]);
                        }
                    }
                }
                i = i + 1;
            }
            proof {
                assert forall|d1: int, d2: int| 0 <= d1 < vr && 0 <= d2 < vr && d1 != d2 implies
                    #[trigger] db.tables[t as int][d1][c as int] != #[trigger] db.tables[t as int][d2][c as int] by {
                    assert(db.tables[t as int][d1][c as int] == tcol_value(*col, d1));
                    assert(db.tables[t as int][d2][c as int] == tcol_value(*col, d2));
                    if d1 < d2 {
                        assert(v@[d1] < v@[d2]);
                    } else {
                        assert(v@[d2] < v@[d1]);
                    }
                }
            }
            true
        },
        TCol::I64(v) => {
            let mut i: usize = 1;
            while i < vr
                invariant
                    1 <= i,
                    vr <= v@.len(),
                    forall|a: int, b: int| 0 <= a < b < i && b < vr ==> #[trigger] v@[a] < #[trigger] v@[b],
                decreases vr - i,
            {
                if v[i - 1] >= v[i] {
                    return false;
                }
                proof {
                    assert forall|a: int, b: int| 0 <= a < b < i + 1 && b < vr implies #[trigger] v@[a] < #[trigger] v@[b] by {
                        if b == i && a < i - 1 {
                            assert(v@[a] < v@[i - 1]);
                        }
                    }
                }
                i = i + 1;
            }
            proof {
                assert forall|d1: int, d2: int| 0 <= d1 < vr && 0 <= d2 < vr && d1 != d2 implies
                    #[trigger] db.tables[t as int][d1][c as int] != #[trigger] db.tables[t as int][d2][c as int] by {
                    assert(db.tables[t as int][d1][c as int] == tcol_value(*col, d1));
                    assert(db.tables[t as int][d2][c as int] == tcol_value(*col, d2));
                    if d1 < d2 {
                        assert(v@[d1] < v@[d2]);
                    } else {
                        assert(v@[d2] < v@[d1]);
                    }
                }
            }
            true
        },
        _ => small_distinct(tb, t, c, vr, Ghost(db)),
    }
}

/// Largest table whose column values are compared pairwise.
pub const SMALL_ROWS: usize = 1024;

/// The rows `0 .. vr` of a column of a small table have pairwise distinct values (`false`: not checked).
fn small_distinct(tb: &Tables, t: usize, c: usize, vr: usize, Ghost(db): Ghost<Database>) -> (r: bool)
    requires
        tables_ok(tb, db),
        t < crate::flat_tables::TABLE_COUNT,
        c < table_width(t as int),
        vr <= db.tables[t as int].len(),
    ensures
        r ==> forall|d1: int, d2: int| 0 <= d1 < vr && 0 <= d2 < vr && d1 != d2 ==>
            #[trigger] db.tables[t as int][d1][c as int] != #[trigger] db.tables[t as int][d2][c as int],
{
    if vr > SMALL_ROWS {
        return false;
    }
    let mut a: usize = 0;
    while a < vr
        invariant
            tables_ok(tb, db),
            t < crate::flat_tables::TABLE_COUNT,
            c < table_width(t as int),
            vr <= db.tables[t as int].len(),
            a <= vr,
            forall|d1: int, d2: int| 0 <= d1 < a && 0 <= d2 < vr && d1 != d2 ==>
                #[trigger] db.tables[t as int][d1][c as int] != #[trigger] db.tables[t as int][d2][c as int],
        decreases vr - a,
    {
        let va = cell(tb, t, c, a, Ghost(db));
        let mut b: usize = 0;
        while b < vr
            invariant
                tables_ok(tb, db),
                t < crate::flat_tables::TABLE_COUNT,
                c < table_width(t as int),
                vr <= db.tables[t as int].len(),
                a < vr,
                b <= vr,
                va@ == db.tables[t as int][a as int][c as int],
                forall|d2: int| 0 <= d2 < b && d2 != a ==> db.tables[t as int][a as int][c as int] != #[trigger] db.tables[t as int][d2][c as int],
            decreases vr - b,
        {
            if b != a {
                let vb = cell(tb, t, c, b, Ghost(db));
                if sval_same(va, vb) {
                    return false;
                }
            }
            b = b + 1;
        }
        a = a + 1;
    }
    true
}

/// A stored column of a variant without NULLs (neither nullable nor a dictionary with a NULL code).
pub open spec fn nonnull_col(col: TCol) -> bool {
    !(col is Nul) && !(col is Dk)
}

/// Whether column `c` of table `t` is of a variant without NULLs (`nonnull_col`; `false` for an empty table).
fn col_nonnull(tb: &Tables, t: usize, c: usize, Ghost(db): Ghost<Database>) -> (r: bool)
    requires tables_ok(tb, db), t < crate::flat_tables::TABLE_COUNT, c < table_width(t as int),
    ensures r ==> tb.rows@[t as int] > 0 && nonnull_col(tb.cols@[t as int][c as int]),
{
    if tb.rows[t] == 0 {
        return false;
    }
    proof {
        assert(table_ok(tb, db, t as int));
    }
    match &tb.cols[t][c] {
        TCol::Nul(_, _) => false,
        TCol::Dk { .. } => false,
        _ => true,
    }
}

proof fn lemma_cell_not_null(tb: &Tables, db: Database, t: int, c: int, d: int)
    requires tables_ok(tb, db), 0 <= t < crate::flat_tables::TABLE_COUNT, 0 <= c < table_width(t), 0 <= d < db.tables[t].len(),
        tb.rows@[t] > 0, nonnull_col(tb.cols@[t][c]),
    ensures !(db.tables[t][d][c] is Null),
{
    assert(table_ok(tb, db, t));
    assert(tb.rows@[t] > 0);
    assert(db.tables[t][d][c] == tcol_value(tb.cols@[t][c], d));
    match tb.cols@[t][c] {
        TCol::Date(v) => {
            assert(crate::gendb_entry::source_check::date32_val(v@[d]) == Val::Date(v@[d] as int - 10957));
        },
        _ => {},
    }
}

fn key_inj<'a, 'b>(env: &Env<'a, 'b>, sh: &Shape, ks: KSrc, Ghost(db): Ghost<Database>, Ghost(e): Ghost<Expr>) -> (r: bool)
    requires
        env_ok(env, db),
        shape_wf(*sh),
        (ks.dix as int) < sh.keys@.len(),
        kbind(db, env, e, sh.keys@[ks.dix as int], sh.knul@[ks.dix as int], sh.radix@[ks.dix as int] as int, ks.out, ks.tag),
    ensures
        r ==> kinj(db, *sh, ks),
{
    let ghost s = *sh;
    let x = ks.dix;
    let rad = sh.radix[x];
    let nul = sh.knul[x];
    proof {
        assert(rads(s)[x as int] == rad as int);
    }
    match ks.out {
        KOut::Val(ko) => {
            match ko {
                KeyOut::Text { .. } => false,
                KeyOut::Dk { offs, bytes } => {
                    if nul {
                        return false;
                    }
                    proof {
                        assert(kout_wf(db, ks.out, vrad_of(nul, rad as int)));
                        assert(keyout_wf(ko, rad as int));
                        assert forall|d1: int, d2: int| 0 <= d1 < rads(s)[x as int] && 0 <= d2 < rads(s)[x as int] && d1 != d2 implies
                            #[trigger] ksv(db, ks.out, s.knul@[x as int], rads(s)[x as int], d1)
                                != #[trigger] ksv(db, ks.out, s.knul@[x as int], rads(s)[x as int], d2) by {
                            if d1 != offs@.len() - 1 && d2 != offs@.len() - 1 {
                                lemma_dk_order(offs@, bytes@, d1, d2);
                            }
                        }
                    }
                    true
                },
                _ => {
                    proof {
                        assert forall|d1: int, d2: int| 0 <= d1 < rads(s)[x as int] && 0 <= d2 < rads(s)[x as int] && d1 != d2 implies
                            #[trigger] ksv(db, ks.out, s.knul@[x as int], rads(s)[x as int], d1)
                                != #[trigger] ksv(db, ks.out, s.knul@[x as int], rads(s)[x as int], d2) by {
                        }
                    }
                    true
                },
            }
        },
        KOut::Cell { t, c } => {
            let vr: usize = if nul { rad - 1 } else { rad };
            proof {
                assert(kout_wf(db, ks.out, vrad_of(nul, rad as int)));
                assert(vr as int == vrad_of(nul, rad as int));
            }
            if !col_distinct(env.tabs, t, c, vr, Ghost(db)) {
                return false;
            }
            if nul && !col_nonnull(env.tabs, t, c, Ghost(db)) {
                return false;
            }
            proof {
                assert forall|d1: int, d2: int| 0 <= d1 < rads(s)[x as int] && 0 <= d2 < rads(s)[x as int] && d1 != d2 implies
                    #[trigger] ksv(db, ks.out, s.knul@[x as int], rads(s)[x as int], d1)
                        != #[trigger] ksv(db, ks.out, s.knul@[x as int], rads(s)[x as int], d2) by {
                    if nul && d1 == rad - 1 {
                        lemma_cell_not_null(env.tabs, db, t as int, c as int, d2);
                    } else if nul && d2 == rad - 1 {
                        lemma_cell_not_null(env.tabs, db, t as int, c as int, d1);
                    }
                }
            }
            true
        },
    }
}

pub fn check_inj<'a, 'b>(env: &Env<'a, 'b>, sh: &Shape, ksrc: &Vec<KSrc>, Ghost(db): Ghost<Database>, Ghost(kv): Ghost<Seq<Expr>>,
    Ghost(av): Ghost<Seq<Agg>>) -> (r: bool)
    requires
        env_ok(env, db),
        shape_wf(*sh),
        binds2(db, env, *sh, ksrc@, kv, av),
    ensures
        r ==> digits_inj(db, *sh, ksrc@),
{
    let ghost s = *sh;
    let nd = sh.keys.len();
    let nk = ksrc.len();
    let mut x: usize = 0;
    while x < nd
        invariant
            env_ok(env, db),
            s == *sh,
            shape_wf(s),
            binds2(db, env, s, ksrc@, kv, av),
            nd == s.keys@.len(),
            nk == ksrc@.len(),
            x <= nd,
            forall|x2: int| 0 <= x2 < x ==> #[trigger] has_inj(db, s, ksrc@, x2),
        decreases nd - x,
    {
        let mut found = false;
        let mut p: usize = 0;
        while p < nk && !found
            invariant
                env_ok(env, db),
                s == *sh,
                shape_wf(s),
                binds2(db, env, s, ksrc@, kv, av),
                nd == s.keys@.len(),
                nk == ksrc@.len(),
                x < nd,
                p <= nk,
                found ==> exists|p2: int| 0 <= p2 < ksrc@.len() && (#[trigger] ksrc@[p2]).dix == x && kinj(db, s, ksrc@[p2]),
            decreases nk - p,
        {
            let ks = ksrc[p];
            if ks.dix == x {
                proof {
                    assert(kb_of(db, env, kv, s.keys@, s.knul@, s.radix@, ksrc@, p as int));
                }
                if key_inj(env, sh, ks, Ghost(db), Ghost(kv[p as int])) {
                    found = true;
                    proof {
                        assert(ksrc@[p as int].dix == x && kinj(db, s, ksrc@[p as int]));
                    }
                }
            }
            p = p + 1;
        }
        if !found {
            return false;
        }
        proof {
            assert(has_inj(db, s, ksrc@, x as int));
        }
        x = x + 1;
    }
    true
}

pub proof fn lemma_kdec2_inj(db: Database, sh: Shape, ksrc: Seq<KSrc>, i1: int, i2: int)
    requires shape_wf(sh), digits_inj(db, sh, ksrc), 0 <= i1 < sh.ng, 0 <= i2 < sh.ng, i1 != i2,
    ensures kdec2(db, sh, ksrc, i1) != kdec2(db, sh, ksrc, i2),
{
    let nd = sh.keys@.len() as int;
    let rad = rads(sh);
    lemma_enc_dec(i1, rad, nd);
    lemma_enc_dec(i2, rad, nd);
    let ds1 = dec(i1, rad, nd);
    let ds2 = dec(i2, rad, nd);
    if ds1 =~= ds2 {
        assert(false);
    }
    let x = choose|x: int| 0 <= x < nd && ds1[x] != ds2[x];
    assert(has_inj(db, sh, ksrc, x));
    let p = choose|p: int| 0 <= p < ksrc.len() && (#[trigger] ksrc[p]).dix == x && kinj(db, sh, ksrc[p]);
    assert(0 <= ds1[x] < rad[x] && 0 <= ds2[x] < rad[x]);
    assert(kdec2(db, sh, ksrc, i1)[p] == ksrc_val(db, sh, ksrc[p], ds1));
    assert(kdec2(db, sh, ksrc, i2)[p] == ksrc_val(db, sh, ksrc[p], ds2));
}

pub proof fn lemma_mstate_id(db: Database, sh: Shape, ksrc: Seq<KSrc>, iv: Seq<Seq<u32>>, n: int, pos: Seq<usize>, cnt: Seq<i64>,
    acc: Seq<i128>, nn: Seq<i64>)
    requires
        shape_wf(sh),
        digits_inj(db, sh, ksrc),
        cmp_exact(sh, iv, 0, n, pos, cnt, acc, nn),
    ensures
        ({
            let keys = Seq::new(pos.len(), |o: int| kdec2(db, sh, ksrc, pos[o] as int));
            let wit = Seq::new(pos.len(), |o: int| o);
            &&& mstate(db, sh, ksrc, iv, n, pos, pos.len() as int, keys, wit, cnt, acc, nn)
            &&& forall|g1: int, g2: int| 0 <= g1 < keys.len() && 0 <= g2 < keys.len() && g1 != g2 ==> keys[g1] != keys[g2]
        }),
{
    let m = pos.len() as int;
    let keys = Seq::new(pos.len(), |o: int| kdec2(db, sh, ksrc, pos[o] as int));
    let wit = Seq::new(pos.len(), |o: int| o);
    lemma_exact_ent(sh, iv, 0, n, pos, cnt, acc, nn);
    assert forall|o2: int| 0 <= o2 < m implies keys.contains(#[trigger] kdec2(db, sh, ksrc, pos[o2] as int)) by {
        assert(keys[o2] == kdec2(db, sh, ksrc, pos[o2] as int));
    }
    assert forall|g: int| 0 <= g < keys.len() implies #[trigger] scells(sh, iv, n, cnt, acc, nn, g, selk(db, sh, ksrc, pos, m, keys[g])) by {
        let i0 = pos[g] as int;
        let sel = selk(db, sh, ksrc, pos, m, keys[g]);
        assert forall|i: int| #[trigger] sel(i) == (i == i0) by {
            if sel(i) {
                let o = choose|o: int| 0 <= o < m && #[trigger] pos[o] as int == i;
                if i != i0 {
                    lemma_kdec2_inj(db, sh, ksrc, i, i0);
                }
            }
            if i == i0 {
                assert(listed(pos, m, i0));
            }
        }
        assert(cells_at(sh, iv, 0, n, cnt, acc, nn, g, i0));
        lemma_s_single(sh, iv, sel, i0, 0, 0, n);
        assert forall|j: int| 0 <= j < sh.na implies #[trigger] acc[cix(g, j, sh.na as int)] as int == sacc(sh, iv, sel, j, 0, n) by {
            lemma_s_single(sh, iv, sel, i0, j, 0, n);
        }
        if sh.vc {
            assert forall|j: int| 0 <= j < sh.na implies #[trigger] nn[cix(g, j, sh.na as int)] as int == snn(sh, iv, sel, j, 0, n) by {
                lemma_s_single(sh, iv, sel, i0, j, 0, n);
            }
        }
    }
    assert forall|g1: int, g2: int| 0 <= g1 < keys.len() && 0 <= g2 < keys.len() && g1 != g2 implies keys[g1] != keys[g2] by {
        assert(pos[g1] != pos[g2]) by {
            if g1 < g2 {
                assert(pos[g1] < pos[g2]);
            } else {
                assert(pos[g2] < pos[g1]);
            }
        }
        lemma_kdec2_inj(db, sh, ksrc, pos[g1] as int, pos[g2] as int);
    }
}

pub fn key_val<'a, 'b>(env: &Env<'a, 'b>, sh: &Shape, ksrc: &Vec<KSrc>, p: usize, i: usize, Ghost(db): Ghost<Database>,
    Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>) -> (v: SVal<'a>)
    requires
        env_ok(env, db),
        shape_wf(*sh),
        binds2(db, env, *sh, ksrc@, kv, av),
        i < sh.ng,
        p < ksrc@.len(),
    ensures
        v@ == kdec2(db, *sh, ksrc@, i as int)[p as int],
        sval_ok(v),
{
    let ghost s = *sh;
    let nd = sh.keys.len();
    proof {
        assert(rads(s) == s.radix@.map_values(|x: usize| x as int));
        assert(kv.len() == ksrc@.len());
        assert(kb_of(db, env, kv, s.keys@, s.knul@, s.radix@, ksrc@, p as int));
    }
    let ks = ksrc[p];
    let x = ks.dix;
    let d = dec_digit(&sh.radix, i, x, Ghost(nd as int));
    let r = sh.radix[x];
    let ghost vr = vrad_of(s.knul@[x as int], r as int);
    let v: SVal<'a> = if sh.knul[x] && d == r - 1 {
        SVal::Null
    } else {
        match ks.out {
            KOut::Val(ko) => keyval_exec(&ko, d, Ghost(vr)),
            KOut::Cell { t, c } => cell(env.tabs, t, c, d, Ghost(db)),
        }
    };
    proof {
        assert(v@ == kdec2(db, s, ksrc@, i as int)[p as int]);
    }
    v
}

/// The key columns of the entries: column `p`, row `o` is key `p` of the key row of group `pos[o]`.
pub fn key_cols2<'a, 'b>(env: &Env<'a, 'b>, sh: &Shape, ksrc: &Vec<KSrc>, pos: &Vec<usize>, Ghost(db): Ghost<Database>,
    Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>) -> (cols: Vec<Vec<SVal<'a>>>)
    requires
        env_ok(env, db),
        shape_wf(*sh),
        binds2(db, env, *sh, ksrc@, kv, av),
        forall|o: int| 0 <= o < pos@.len() ==> (#[trigger] pos@[o] as int) < sh.ng,
    ensures
        cols@.len() == ksrc@.len(),
        forall|p: int| 0 <= p < ksrc@.len() ==> (#[trigger] cols@[p])@.len() == pos@.len(),
        forall|p: int, o: int| 0 <= p < ksrc@.len() && 0 <= o < pos@.len() ==>
            (#[trigger] cols@[p]@[o])@ == kdec2(db, *sh, ksrc@, pos@[o] as int)[p] && sval_ok(cols@[p]@[o]),
{
    let nk = ksrc.len();
    let m = pos.len();
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::with_capacity(nk);
    let mut p: usize = 0;
    while p < nk
        invariant
            env_ok(env, db),
            shape_wf(*sh),
            binds2(db, env, *sh, ksrc@, kv, av),
            forall|o2: int| 0 <= o2 < pos@.len() ==> (#[trigger] pos@[o2] as int) < sh.ng,
            nk == ksrc@.len(),
            m == pos@.len(),
            p <= nk,
            cols@.len() == p,
            forall|p2: int| 0 <= p2 < p ==> (#[trigger] cols@[p2])@.len() == m,
            forall|p2: int, o2: int| 0 <= p2 < p && 0 <= o2 < m ==>
                (#[trigger] cols@[p2]@[o2])@ == kdec2(db, *sh, ksrc@, pos@[o2] as int)[p2] && sval_ok(cols@[p2]@[o2]),
        decreases nk - p,
    {
        let mut col: Vec<SVal<'a>> = Vec::with_capacity(m);
        let mut o: usize = 0;
        while o < m
            invariant
                env_ok(env, db),
                shape_wf(*sh),
                binds2(db, env, *sh, ksrc@, kv, av),
                forall|o2: int| 0 <= o2 < pos@.len() ==> (#[trigger] pos@[o2] as int) < sh.ng,
                nk == ksrc@.len(),
                m == pos@.len(),
                p < nk,
                o <= m,
                col@.len() == o,
                forall|o2: int| 0 <= o2 < o ==> (#[trigger] col@[o2])@ == kdec2(db, *sh, ksrc@, pos@[o2] as int)[p as int]
                    && sval_ok(col@[o2]),
            decreases m - o,
        {
            let v = key_val(env, sh, ksrc, p, pos[o], Ghost(db), Ghost(kv), Ghost(av));
            col.push(v);
            o = o + 1;
        }
        let ghost c0 = cols@;
        cols.push(col);
        proof {
            assert forall|p2: int| 0 <= p2 < p + 1 implies (#[trigger] cols@[p2])@.len() == m by {
                if p2 < p {
                    assert(cols@[p2] == c0[p2]);
                }
            }
            assert forall|p2: int, o2: int| 0 <= p2 < p + 1 && 0 <= o2 < m implies
                (#[trigger] cols@[p2]@[o2])@ == kdec2(db, *sh, ksrc@, pos@[o2] as int)[p2] && sval_ok(cols@[p2]@[o2]) by {
                if p2 < p {
                    assert(cols@[p2] == c0[p2]);
                }
            }
        }
        p = p + 1;
    }
    cols
}

// =========================================================================================== key columns on tasks

/// The value of row `i` of a stored column, `no_unwind` (`None`: a layout read only on the calling thread).
fn tcol_get(col: &TCol, i: usize, Ghost(n): Ghost<int>) -> (r: Option<SVal<'static>>)
    requires tcol_wf(*col, n), 0 <= i < n,
    ensures r matches Some(v) ==> v@ == tcol_value(*col, i as int),
    no_unwind
{
    match col {
        TCol::I32(v) => Some(SVal::Int(v[i] as i64)),
        TCol::I64(v) => Some(SVal::Int(v[i])),
        TCol::N32(v, sc) => Some(SVal::Num(v[i] as i128, *sc)),
        TCol::N64(v, sc) => Some(SVal::Num(v[i] as i128, *sc)),
        TCol::N128(v, sc) => Some(SVal::Num(v[i], *sc)),
        TCol::T32(o, b) => {
            let lo = o[i] as usize;
            let hi = o[i + 1] as usize;
            proof {
                assert(o@[i as int] <= o@[i + 1] <= b@.len());
            }
            let (_, tail) = b.split_at(lo);
            let (mid, _) = tail.split_at(hi - lo);
            proof {
                assert(mid@ =~= b@.subrange(lo as int, hi as int));
            }
            Some(SVal::Text(mid))
        },
        TCol::T64Z(o, b) => {
            let a = o[i];
            let z = o[i + 1];
            proof {
                assert(0 <= o@[i as int] <= o@[i + 1] <= b@.len());
            }
            let lo = a as usize;
            let hi = z as usize;
            let (_, tail) = b.split_at(lo);
            let (mid, _) = tail.split_at(hi - lo);
            proof {
                assert(mid@ =~= b@.subrange(lo as int, hi as int));
            }
            Some(SVal::Text(mid))
        },
        TCol::Dict { codes, offs, bytes } => {
            let d = codes[i] as usize;
            proof {
                assert((codes@[i as int] as int) < offs@.len() - 1);
                assert(offs@[d as int] <= offs@[d + 1] <= bytes@.len());
            }
            let lo = offs[d] as usize;
            let hi = offs[d + 1] as usize;
            let (_, tail) = bytes.split_at(lo);
            let (mid, _) = tail.split_at(hi - lo);
            proof {
                assert(mid@ =~= bytes@.subrange(lo as int, hi as int));
            }
            Some(SVal::Text(mid))
        },
        _ => None,
    }
}

/// The value of a row-id key on digit `d` of radix `r`: NULL on the NULL digit, else row `d` of the column.
pub open spec fn kcell(col: TCol, nul: bool, r: int, d: int) -> Val {
    if nul && d == r - 1 { Val::Null } else { tcol_value(col, d) }
}

/// The task of one row-id key column: entry `o` is the column's value at the key's digit of group `pos[o]`.
pub struct KeyTask {
    pub key: usize,
    pub radix: Vec<usize>,
    pub x: usize,
    pub nul: bool,
    pub col: TCol,
    pub rows: usize,
    pub pos: Arc<Vec<usize>>,
    pub out: Vec<SVal<'static>>,
}

impl WorkerTask for KeyTask {
    type Output = (Vec<SVal<'static>>, bool, usize);

    open spec fn pre(&self) -> bool {
        let rv = self.radix@.map_values(|y: usize| y as int);
        &&& rad_ok(rv, self.radix@.len() as int)
        &&& self.x < self.radix@.len()
        &&& forall|o: int| 0 <= o < (*self.pos)@.len() ==> (#[trigger] (*self.pos)@[o] as int) < prodr(rv, self.radix@.len() as int)
        &&& vrad_of(self.nul, self.radix@[self.x as int] as int) <= self.rows
        &&& tcol_wf(self.col, self.rows as int)
        &&& self.out@.len() == (*self.pos)@.len()
    }

    open spec fn post(&self, out: (Vec<SVal<'static>>, bool, usize)) -> bool {
        let rv = self.radix@.map_values(|y: usize| y as int);
        &&& out.2 == self.key
        &&& out.0@.len() == (*self.pos)@.len()
        &&& out.1 ==> forall|o: int| 0 <= o < (*self.pos)@.len() ==> (#[trigger] out.0@[o])@
                == kcell(self.col, self.nul, self.radix@[self.x as int] as int, dec((*self.pos)@[o] as int, rv, self.radix@.len() as int)[self.x as int])
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.rows as u64)
    }

    fn run(self) -> (out: (Vec<SVal<'static>>, bool, usize)) {
        let KeyTask { key, radix, x, nul, col, rows, pos, out } = self;
        let ghost rv = radix@.map_values(|y: usize| y as int);
        let ghost nd = radix@.len() as int;
        let mut out = out;
        let pl: &Vec<usize> = &*pos;
        let m = pl.len();
        let nr = radix.len();
        let r = radix[x];
        let mut ok = true;
        let mut o: usize = 0;
        while o < m
            invariant
                rv == radix@.map_values(|y: usize| y as int),
                nd == radix@.len(),
                nr == nd,
                rad_ok(rv, nd),
                x < nd,
                r == radix@[x as int],
                m == pl@.len(),
                forall|o2: int| 0 <= o2 < m ==> (#[trigger] pl@[o2] as int) < prodr(rv, nd),
                vrad_of(nul, r as int) <= rows,
                tcol_wf(col, rows as int),
                out@.len() == m,
                o <= m,
                ok ==> forall|o2: int| 0 <= o2 < o ==> (#[trigger] out@[o2])@ == kcell(col, nul, r as int, dec(pl@[o2] as int, rv, nd)[x as int]),
            decreases m - o,
        {
            let d = dec_digit(&radix, pl[o], x, Ghost(nd));
            let mut got = true;
            let v = if nul && d == r - 1 {
                SVal::Null
            } else {
                match tcol_get(&col, d, Ghost(rows as int)) {
                    Some(v) => v,
                    None => {
                        got = false;
                        SVal::Null
                    },
                }
            };
            if !got {
                // a layout read only on the calling thread: stop, the caller builds this column
                ok = false;
                o = m;
            } else {
                proof {
                    assert(v@ == kcell(col, nul, r as int, d as int));
                }
                let ghost o0 = out@;
                out[o] = v;
                proof {
                    if ok {
                        assert forall|o2: int| 0 <= o2 < o + 1 implies (#[trigger] out@[o2])@ == kcell(col, nul, r as int, dec(pl@[o2] as int, rv, nd)[x as int]) by {
                            if o2 < o {
                                assert(out@[o2] == o0[o2]);
                            }
                        }
                    }
                }
                o = o + 1;
            }
        }
        (out, ok, key)
    }
}

pub open spec fn ktask_ok(tabs: &Tables, sh: Shape, ksrc: Seq<KSrc>, k: KeyTask) -> bool {
    &&& k.key < ksrc.len()
    &&& k.x == ksrc[k.key as int].dix
    &&& k.x < sh.knul@.len()
    &&& k.nul == sh.knul@[k.x as int]
    &&& k.radix@ == sh.radix@
    &&& match ksrc[k.key as int].out {
        KOut::Cell { t, c } => k.col == tabs.cols@[t as int][c as int] && k.rows == tabs.rows@[t as int] && tabs.rows@[t as int] > 0,
        _ => false,
    }
}

/// Key column `p` of the entries, entry by entry on the calling thread.
fn key_col<'a, 'b>(env: &Env<'a, 'b>, sh: &Shape, ksrc: &Vec<KSrc>, p: usize, pos: &Vec<usize>, Ghost(db): Ghost<Database>,
    Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>) -> (col: Vec<SVal<'a>>)
    requires
        env_ok(env, db),
        shape_wf(*sh),
        binds2(db, env, *sh, ksrc@, kv, av),
        forall|o: int| 0 <= o < pos@.len() ==> (#[trigger] pos@[o] as int) < sh.ng,
        p < ksrc@.len(),
    ensures
        col@.len() == pos@.len(),
        forall|o: int| 0 <= o < pos@.len() ==> (#[trigger] col@[o])@ == kdec2(db, *sh, ksrc@, pos@[o] as int)[p as int]
            && sval_ok(col@[o]),
{
    let m = pos.len();
    let mut col: Vec<SVal<'a>> = Vec::with_capacity(m);
    let mut o: usize = 0;
    while o < m
        invariant
            env_ok(env, db),
            shape_wf(*sh),
            binds2(db, env, *sh, ksrc@, kv, av),
            forall|o2: int| 0 <= o2 < pos@.len() ==> (#[trigger] pos@[o2] as int) < sh.ng,
            p < ksrc@.len(),
            m == pos@.len(),
            o <= m,
            col@.len() == o,
            forall|o2: int| 0 <= o2 < o ==> (#[trigger] col@[o2])@ == kdec2(db, *sh, ksrc@, pos@[o2] as int)[p as int]
                && sval_ok(col@[o2]),
        decreases m - o,
    {
        let v = key_val(env, sh, ksrc, p, pos[o], Ghost(db), Ghost(kv), Ghost(av));
        col.push(v);
        o = o + 1;
    }
    col
}

proof fn lemma_task_col<'a, 'b>(db: Database, env: &Env<'a, 'b>, sh: Shape, ksrc: Seq<KSrc>, kv: Seq<Expr>, av: Seq<Agg>,
    p: int, t: usize, c: usize, i: int, v: Val)
    requires
        env_ok(env, db),
        shape_wf(sh),
        binds2(db, env, sh, ksrc, kv, av),
        0 <= p < ksrc.len(),
        ksrc[p].out == (KOut::Cell { t, c }),
        env.tabs.rows@[t as int] > 0,
        0 <= i < sh.ng,
        v == kcell(env.tabs.cols@[t as int][c as int], sh.knul@[ksrc[p].dix as int], sh.radix@[ksrc[p].dix as int] as int,
            dec(i, sh.radix@.map_values(|y: usize| y as int), sh.radix@.len() as int)[ksrc[p].dix as int]),
    ensures
        v == kdec2(db, sh, ksrc, i)[p],
        crate::exec::domain::val_ts_ok(v),
{
    let x = ksrc[p].dix as int;
    let nd = sh.keys@.len() as int;
    assert(rads(sh) == sh.radix@.map_values(|y: usize| y as int));
    assert(kv.len() == ksrc.len());
    assert(kb_of(db, env, kv, sh.keys@, sh.knul@, sh.radix@, ksrc, p));
    lemma_enc_dec(i, rads(sh), nd);
    let ds = dec(i, rads(sh), nd);
    let r = sh.radix@[x] as int;
    assert(rads(sh)[x] == r);
    let d = ds[x];
    assert(0 <= d < r);
    assert(kdec2(db, sh, ksrc, i)[p] == ksv(db, ksrc[p].out, sh.knul@[x], r, d));
    if !(sh.knul@[x] && d == r - 1) {
        assert(d < vrad_of(sh.knul@[x], r));
        assert(table_ok(env.tabs, db, t as int));
        assert(db.tables[t as int][d][c as int] == tcol_value(env.tabs.cols@[t as int][c as int], d));
        lemma_table_row(db, t as int, d);
        assert(crate::spec::typing::value_in_column(db.tables[t as int][d][c as int], crate::schema::schema_spec()[t as int].columns[c as int]));
        crate::exec::relational::schema::lemma_db_wf_ts_ok(db);
        assert(crate::exec::domain::row_ts_ok(db.tables[t as int][d]));
    }
}

/// `key_cols2` with the row-id keys over stored columns built on tasks, one per key (`None`: one worker, few
/// entries, more such keys than workers, or a failed join; the caller builds the columns itself).
pub fn key_cols_par<'a, 'b>(env: &Env<'a, 'b>, sh: &Shape, ksrc: &Vec<KSrc>, pos: &Arc<Vec<usize>>, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>)
    -> (r: Option<Vec<Vec<SVal<'a>>>>)
    requires
        env_ok(env, db),
        shape_wf(*sh),
        binds2(db, env, *sh, ksrc@, kv, av),
        forall|o: int| 0 <= o < pos@.len() ==> (#[trigger] pos@[o] as int) < sh.ng,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(cols) ==> {
            &&& cols@.len() == ksrc@.len()
            &&& forall|p: int| 0 <= p < ksrc@.len() ==> (#[trigger] cols@[p])@.len() == pos@.len()
            &&& forall|p: int, o: int| 0 <= p < ksrc@.len() && 0 <= o < pos@.len() ==>
                (#[trigger] cols@[p]@[o])@ == kdec2(db, *sh, ksrc@, pos@[o] as int)[p] && sval_ok(cols@[p]@[o])
        },
{
    let ghost s = *sh;
    let ghost rv = sh.radix@.map_values(|y: usize| y as int);
    let nk = ksrc.len();
    let m = pos.len();
    if workers < 2 || m < KEY_TASK_ROWS {
        return None;
    }
    proof {
        assert(rads(s) == rv);
        assert(kv.len() == ksrc@.len());
    }
    let nd = sh.radix.len();
    let mut radix: Vec<usize> = Vec::new();
    let mut q: usize = 0;
    while q < nd
        invariant q <= nd, nd == sh.radix@.len(), radix@ == sh.radix@.subrange(0, q as int),
        decreases nd - q,
    {
        radix.push(sh.radix[q]);
        q = q + 1;
        proof {
            assert(radix@ =~= sh.radix@.subrange(0, q as int));
        }
    }
    proof {
        assert(radix@ =~= sh.radix@);
    }
    // one task per row-id key over a stored column (in key order)
    let mut tasks: Vec<KeyTask> = Vec::new();
    let mut p: usize = 0;
    while p < nk
        invariant
            env_ok(env, db),
            shape_wf(s),
            *sh == s,
            binds2(db, env, s, ksrc@, kv, av),
            forall|o: int| 0 <= o < pos@.len() ==> (#[trigger] pos@[o] as int) < s.ng,
            radix@ == s.radix@,
            nd == s.radix@.len(),
            1 <= workers <= MAX_WORKERS,
            rv == s.radix@.map_values(|y: usize| y as int),
            rads(s) == rv,
            nk == ksrc@.len(),
            m == pos@.len(),
            p <= nk,
            tasks@.len() <= p,
            tasks@.len() <= MAX_WORKERS,
            forall|y: int| 0 <= y < tasks@.len() ==> {
                &&& (#[trigger] tasks@[y]).pre()
                &&& ktask_ok(env.tabs, s, ksrc@, tasks@[y])
                &&& (*tasks@[y].pos)@ == pos@
            },
        decreases nk - p,
    {
        match ksrc[p].out {
            KOut::Cell { t, c } => {
                proof {
                    assert(kb_of(db, env, kv, s.keys@, s.knul@, s.radix@, ksrc@, p as int));
                }
                if env.tabs.rows[t] > 0 {
                    if tasks.len() >= workers {
                        return None;
                    }
                    let task = make_key_task(env, sh, ksrc, p, t, c, &radix, pos, Ghost(db), Ghost(kv), Ghost(av));
                    let ghost t0 = tasks@;
                    tasks.push(task);
                    proof {
                        assert forall|y: int| 0 <= y < tasks@.len() implies {
                            &&& (#[trigger] tasks@[y]).pre()
                            &&& ktask_ok(env.tabs, s, ksrc@, tasks@[y])
                            &&& (*tasks@[y].pos)@ == pos@
                        } by {
                            if y < t0.len() {
                                assert(tasks@[y] == t0[y]);
                            }
                        }
                    }
                }
            },
            _ => {},
        }
        p = p + 1;
    }
    if tasks.len() == 0 {
        return None;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => {
            return None;
        },
    };
    // the columns in reverse key order: the tasks' outputs popped from the back
    let mut outs = outs;
    let ghost w0 = outs@;
    let mut rev: Vec<Vec<SVal<'a>>> = Vec::new();
    let mut p: usize = nk;
    while p > 0
        invariant
            env_ok(env, db),
            shape_wf(s),
            *sh == s,
            binds2(db, env, s, ksrc@, kv, av),
            forall|o: int| 0 <= o < pos@.len() ==> (#[trigger] pos@[o] as int) < s.ng,
            rv == s.radix@.map_values(|y: usize| y as int),
            rads(s) == rv,
            nk == ksrc@.len(),
            m == pos@.len(),
            p <= nk,
            rev@.len() == nk - p,
            outs@.len() <= ts.len(),
            outs@ == w0.subrange(0, outs@.len() as int),
            w0.len() == ts.len(),
            forall|y: int| 0 <= y < ts.len() ==> (#[trigger] ts[y]).post(w0[y]) && ktask_ok(env.tabs, s, ksrc@, ts[y]) && (*ts[y].pos)@ == pos@,
            forall|z: int| 0 <= z < rev@.len() ==> (#[trigger] rev@[z])@.len() == m,
            forall|z: int, o: int| 0 <= z < rev@.len() && 0 <= o < m ==>
                (#[trigger] rev@[z]@[o])@ == kdec2(db, s, ksrc@, pos@[o] as int)[nk - 1 - z] && sval_ok(rev@[z]@[o]),
        decreases p,
    {
        let pk = p - 1;
        let mut done = false;
        let mut colv: Vec<SVal<'a>> = Vec::new();
        proof {
            assert(kb_of(db, env, kv, s.keys@, s.knul@, s.radix@, ksrc@, pk as int));
        }
        match ksrc[pk].out {
            KOut::Cell { t, c } => {
                if env.tabs.rows[t] > 0 {
                    // this key's task is the last one not taken yet
                    let ghost yk = outs@.len() - 1;
                    match outs.pop() {
                        Some((v, ok, key)) => {
                            if ok && key == pk {
                                proof {
                                    assert((v, ok, key) == w0[yk]);
                                    assert(ts[yk].post(w0[yk]));
                                    assert(ktask_ok(env.tabs, s, ksrc@, ts[yk]));
                                    assert(ts[yk].key == pk);
                                    let tk = ts[yk];
                                    assert(v@.len() == m);
                                    assert(tk.radix@.map_values(|y: usize| y as int) =~= rv);
                                    assert forall|o: int| 0 <= o < m implies (#[trigger] v@[o])@ == kdec2(db, s, ksrc@, pos@[o] as int)[pk as int]
                                        && sval_ok(v@[o]) by {
                                        assert(v@[o]@ == kcell(tk.col, tk.nul, tk.radix@[tk.x as int] as int,
                                            dec((*tk.pos)@[o] as int, rv, tk.radix@.len() as int)[tk.x as int]));
                                        lemma_task_col(db, env, s, ksrc@, kv, av, pk as int, t, c, pos@[o] as int, v@[o]@);
                                    }
                                }
                                colv = v;
                                done = true;
                            }
                        },
                        None => {
                            return None;
                        },
                    }
                }
            },
            _ => {},
        }
        if !done {
            colv = key_col(env, sh, ksrc, pk, &**pos, Ghost(db), Ghost(kv), Ghost(av));
        }
        let ghost r0 = rev@;
        rev.push(colv);
        proof {
            assert forall|z: int| 0 <= z < rev@.len() implies (#[trigger] rev@[z])@.len() == m by {
                if z < r0.len() {
                    assert(rev@[z] == r0[z]);
                }
            }
            assert forall|z: int, o: int| 0 <= z < rev@.len() && 0 <= o < m implies
                (#[trigger] rev@[z]@[o])@ == kdec2(db, s, ksrc@, pos@[o] as int)[nk - 1 - z] && sval_ok(rev@[z]@[o]) by {
                if z < r0.len() {
                    assert(rev@[z] == r0[z]);
                }
            }
        }
        p = pk;
    }
    // back to key order
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::new();
    let ghost rv0 = rev@;
    let mut z: usize = 0;
    while z < nk
        invariant
            z <= nk,
            nk == ksrc@.len(),
            rv0.len() == nk,
            rev@ == rv0.subrange(0, nk - z),
            cols@.len() == z,
            forall|z2: int| 0 <= z2 < nk ==> (#[trigger] rv0[z2])@.len() == m,
            forall|z2: int, o: int| 0 <= z2 < nk && 0 <= o < m ==>
                (#[trigger] rv0[z2]@[o])@ == kdec2(db, s, ksrc@, pos@[o] as int)[nk - 1 - z2] && sval_ok(rv0[z2]@[o]),
            forall|p2: int| 0 <= p2 < z ==> #[trigger] cols@[p2] == rv0[nk - 1 - p2],
        decreases nk - z,
    {
        let ghost c0 = cols@;
        let cv = match rev.pop() {
            Some(cv) => cv,
            None => {
                return None;
            },
        };
        proof {
            assert(cv == rv0[nk - 1 - z]);
        }
        cols.push(cv);
        proof {
            assert forall|p2: int| 0 <= p2 < z + 1 implies #[trigger] cols@[p2] == rv0[nk - 1 - p2] by {
                if p2 < z {
                    assert(cols@[p2] == c0[p2]);
                }
            }
        }
        z = z + 1;
    }
    proof {
        assert forall|p2: int| 0 <= p2 < nk implies (#[trigger] cols@[p2])@.len() == m by {
            assert(cols@[p2] == rv0[nk - 1 - p2]);
        }
        assert forall|p2: int, o: int| 0 <= p2 < nk && 0 <= o < m implies
            (#[trigger] cols@[p2]@[o])@ == kdec2(db, s, ksrc@, pos@[o] as int)[p2] && sval_ok(cols@[p2]@[o]) by {
            assert(cols@[p2] == rv0[nk - 1 - p2]);
            assert(nk - 1 - (nk - 1 - p2) == p2);
        }
    }
    Some(cols)
}

fn make_key_task<'a, 'b>(env: &Env<'a, 'b>, sh: &Shape, ksrc: &Vec<KSrc>, p: usize, t: usize, c: usize, radix: &Vec<usize>,
    pos: &Arc<Vec<usize>>, Ghost(db): Ghost<Database>, Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>) -> (k: KeyTask)
    requires
        env_ok(env, db),
        shape_wf(*sh),
        binds2(db, env, *sh, ksrc@, kv, av),
        forall|o: int| 0 <= o < pos@.len() ==> (#[trigger] pos@[o] as int) < sh.ng,
        p < ksrc@.len(),
        ksrc@[p as int].out == (KOut::Cell { t, c }),
        t < crate::flat_tables::TABLE_COUNT,
        env.tabs.rows@[t as int] > 0,
        radix@ == sh.radix@,
    ensures
        k.pre(),
        ktask_ok(env.tabs, *sh, ksrc@, k),
        (*k.pos)@ == pos@,
{
    let ghost s = *sh;
    let ghost rv = sh.radix@.map_values(|y: usize| y as int);
    proof {
        assert(rads(s) == rv);
        assert(kv.len() == ksrc@.len());
        assert(kb_of(db, env, kv, s.keys@, s.knul@, s.radix@, ksrc@, p as int));
        assert(table_ok(env.tabs, db, t as int));
        assert(tcol_wf(env.tabs.cols@[t as int][c as int], env.tabs.rows@[t as int] as int));
    }
    let x = ksrc[p].dix;
    let nd = radix.len();
    let mut rcopy: Vec<usize> = Vec::new();
    let mut q: usize = 0;
    while q < nd
        invariant q <= nd, nd == radix@.len(), rcopy@ == radix@.subrange(0, q as int),
        decreases nd - q,
    {
        rcopy.push(radix[q]);
        q = q + 1;
        proof {
            assert(rcopy@ =~= radix@.subrange(0, q as int));
        }
    }
    proof {
        assert(rcopy@ =~= radix@);
    }
    let col = crate::agent::expressions::compiled_expressions::tcol_copy(&env.tabs.cols[t][c]);
    let m = pos.len();
    let task = KeyTask { key: p, radix: rcopy, x, nul: sh.knul[x], col, rows: env.tabs.rows[t], pos: pos.clone(),
        out: filled_null(m) };
    proof {
        assert(task.radix@.map_values(|y: usize| y as int) =~= rv);
        assert(task.pre());
    }
    task
}

/// `n` NULL values (the buffer of a column task).
fn filled_null(n: usize) -> (v: Vec<SVal<'static>>)
    ensures v@.len() == n,
{
    let mut v: Vec<SVal<'static>> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, v@.len() == i,
        decreases n - i,
    {
        v.push(SVal::Null);
        i = i + 1;
    }
    v
}

/// Fewest entries for which the row-id key columns are built on tasks.
pub const KEY_TASK_ROWS: usize = 0x1_0000;

} // verus!
