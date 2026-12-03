//! LEFT JOIN through a key index of the right side: `left LEFT JOIN t ON #x = #y AND <conditions on t alone>` where
//! the right side is a base table `t` whose key column (position `y`) is an integer column with a key index (`KIx`:
//! per key the table's rows in increasing order). No right tuple list and no hash table is built: the conditions on
//! `t` alone become kernel filters of `t`'s rows whose result is turned into per-row pass flags (segments built in
//! parallel), and the left rows are probed in contiguous chunks on worker tasks: each left row walks its key's index
//! bucket and emits the rows that pass, or one NULL-padded pair; the output is in left order (a following GROUP BY on
//! the left key stays clustered). Two task passes: output bounds per chunk from the bucket sizes, then the pairs into
//! preallocated buffers. The ON condition must be total by the class analysis (hazard H1) and the result is proved
//! equal to `left_join_rows` over the left rows and the table's rows. When a check fails the left source is handed
//! back and the general LEFT JOIN answers.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::scalar::*;
use crate::spec::relation::{null_row, keep_true, left_join_rows, left_join_one};
use crate::schema::schema_spec;
use crate::exec::ast::*;
use crate::gendb_entry::schema_exec::schema_exec;
use crate::engine_link::classes::{VClass, row_in, pred_total};
use crate::engine_link::classes_sound::lemma_pred_total;
use crate::engine_link::classes_exec::pred_total_exec;
use crate::engine_link::locality::{env_agree, db_agree, col_read_ok};
use crate::flat_tables::TABLE_COUNT;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use std::sync::Arc;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::storage_access::key_indexes::*;
use crate::agent::planning::column_references::skip_range;
use crate::agent::joins::left::left_join::{
    lemma_keep_step, pair_rows, lemma_keep_skip, lemma_pair_rows_add, emit, emit1, lemma_emit_push, lemma_put_prefix,
    PROBE_MAX_OUT, lemma_emit_add, PROBE_MIN_ROWS, lemma_null_tuple, lemma_tuple_concat, key_eq_pred, all_conj_true,
    is_key_eq, lemma_all_push, on_total, has_key, truth_matrix, lemma_on_conjs, lemma_has_key, eq_true, lemma_key_eq,
    lemma_base_key, pair_row, lemma_emit_plain, find_key, lemma_rows_width, int_keys, concat_posmap, tuple_classes,
    lemma_left_join_link, lemma_prefix_right
};
use crate::agent::joins::left::right_row_pass_flags::{flags_ok, flag_at, flags_from_ids, like_flags, like_conj, LikeConj, like_pass};
use crate::agent::filters::scan_kernels::{txt_wf};
use crate::agent::expressions::text::like_and_substring::like_pattern_wf;
use crate::agent::relations::tuple_lists::null_tuple;
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_cbnd};
use crate::agent::relations::sources::{Src, src_ok};

verus! {

// ------------------------------------------------------------------------------------------- index matches

/// The rows of index positions `b .. k` whose pass flag is set, in position order.
pub open spec fn bm(ix: KIx, ps: Seq<bool>, b: int, k: int) -> Seq<u32>
    decreases k - b,
{
    if k <= b {
        Seq::empty()
    } else if ps[kix_row(ix, k - 1)] {
        bm(ix, ps, b, k - 1).push(kix_row(ix, k - 1) as u32)
    } else {
        bm(ix, ps, b, k - 1)
    }
}

/// The right rows matching left row `i`: the passing rows of its key's bucket (none for a NULL key).
pub open spec fn ixm(keys: Seq<i64>, nul: Seq<bool>, ix: KIx, ps: Seq<bool>, i: int) -> Seq<u32> {
    if nul[i] {
        Seq::empty()
    } else {
        bm(ix, ps, kbounds(ix, keys[i] as int).0, kbounds(ix, keys[i] as int).1)
    }
}

/// The right ids of left row `i`'s pairs: its matches, or one `NULL_ID`.
pub open spec fn ix_one_r(keys: Seq<i64>, nul: Seq<bool>, ix: KIx, ps: Seq<bool>, i: int) -> Seq<u32> {
    let m = ixm(keys, nul, ix, ps, i);
    if m.len() == 0 { seq![NULL_ID] } else { m }
}

pub open spec fn ix_one_l(keys: Seq<i64>, nul: Seq<bool>, ix: KIx, ps: Seq<bool>, i: int) -> Seq<u32> {
    Seq::new(ix_one_r(keys, nul, ix, ps, i).len(), |_r: int| i as u32)
}

pub open spec fn ix_range_l(keys: Seq<i64>, nul: Seq<bool>, ix: KIx, ps: Seq<bool>, lo: int, hi: int) -> Seq<u32>
    decreases hi - lo,
{
    if hi <= lo { Seq::empty() } else { ix_range_l(keys, nul, ix, ps, lo, hi - 1) + ix_one_l(keys, nul, ix, ps, hi - 1) }
}

pub open spec fn ix_range_r(keys: Seq<i64>, nul: Seq<bool>, ix: KIx, ps: Seq<bool>, lo: int, hi: int) -> Seq<u32>
    decreases hi - lo,
{
    if hi <= lo { Seq::empty() } else { ix_range_r(keys, nul, ix, ps, lo, hi - 1) + ix_one_r(keys, nul, ix, ps, hi - 1) }
}

/// What the probe reads: left keys with NULL flags, the index of column `cr` of `rows`, one pass flag per row.
pub open spec fn ix_in(keys: Seq<i64>, nul: Seq<bool>, ix: KIx, rows: Seq<Row>, cr: int, ps: Seq<bool>) -> bool {
    &&& keys.len() == nul.len()
    &&& keys.len() < NULL_ID
    &&& kix_ok(ix, rows, cr)
    &&& ps.len() == rows.len()
}

pub proof fn lemma_bm_step(ix: KIx, ps: Seq<bool>, b: int, k: int)
    requires b <= k,
    ensures
        bm(ix, ps, b, k + 1) == if ps[kix_row(ix, k)] { bm(ix, ps, b, k).push(kix_row(ix, k) as u32) } else { bm(ix, ps, b, k) },
{
}

pub proof fn lemma_bm_bound(ix: KIx, ps: Seq<bool>, rows: Seq<Row>, cr: int, v: int, k: int)
    requires
        kix_facts(ix, rows, cr, v),
        rows.len() < NULL_ID,
        kbounds(ix, v).0 <= k <= kbounds(ix, v).1,
    ensures
        forall|q: int| 0 <= q < bm(ix, ps, kbounds(ix, v).0, k).len() ==>
            (#[trigger] bm(ix, ps, kbounds(ix, v).0, k)[q] as int) < rows.len(),
    decreases k - kbounds(ix, v).0,
{
    let b = kbounds(ix, v).0;
    if k > b {
        lemma_bm_bound(ix, ps, rows, cr, v, k - 1);
        let m = bm(ix, ps, b, k - 1);
        let x = kix_row(ix, k - 1);
        assert(0 <= x < rows.len());
        if ps[x] {
            assert forall|q: int| 0 <= q < m.push(x as u32).len() implies (#[trigger] m.push(x as u32)[q] as int) < rows.len() by {
                if q < m.len() {
                    assert(m.push(x as u32)[q] == m[q]);
                }
            }
        }
    }
}

pub open spec fn gather_rows(rows: Seq<Row>, m: Seq<u32>) -> Seq<Row> {
    Seq::new(m.len(), |r: int| rows[m[r] as int])
}

/// Walking the rows in order: the kept rows of the first `k` rows are the passing rows of the bucket positions whose
/// rows are below `k` (a prefix `b .. q` of the bucket, since the bucket's rows increase).
proof fn lemma_bucket_keep(rows: Seq<Row>, t: Seq<Truth>, ix: KIx, ps: Seq<bool>, cr: int, v: int, k: int) -> (q: int)
    requires
        kix_facts(ix, rows, cr, v),
        t.len() == rows.len(),
        ps.len() == rows.len(),
        rows.len() < NULL_ID,
        forall|j: int| 0 <= j < rows.len() ==> (#[trigger] t[j] is True) == (rows[j][cr] == Val::Int(v) && ps[j]),
        0 <= k <= rows.len(),
    ensures
        kbounds(ix, v).0 <= q <= kbounds(ix, v).1,
        forall|p: int| kbounds(ix, v).0 <= p < q ==> #[trigger] kix_row(ix, p) < k,
        forall|p: int| q <= p < kbounds(ix, v).1 ==> #[trigger] kix_row(ix, p) >= k,
        keep_true(rows.take(k), t.take(k)) == gather_rows(rows, bm(ix, ps, kbounds(ix, v).0, q)),
    decreases k,
{
    let (b, e) = kbounds(ix, v);
    if k == 0 {
        assert(rows.take(0) =~= Seq::<Row>::empty());
        assert(gather_rows(rows, bm(ix, ps, b, b)) =~= Seq::<Row>::empty());
        assert forall|p: int| b <= p < e implies #[trigger] kix_row(ix, p) >= 0 by {}
        b
    } else {
        let q0 = lemma_bucket_keep(rows, t, ix, ps, cr, v, k - 1);
        lemma_keep_step(rows, t, k - 1);
        let m0 = bm(ix, ps, b, q0);
        if q0 < e && kix_row(ix, q0) == k - 1 {
            // Row `k - 1` is the next row of the bucket.
            assert(rows[k - 1][cr] == Val::Int(v));
            lemma_bm_step(ix, ps, b, q0);
            assert forall|p: int| b <= p < q0 + 1 implies #[trigger] kix_row(ix, p) < k by {
                if p < q0 {
                    assert(kix_row(ix, p) < k - 1);
                }
            }
            assert forall|p: int| q0 + 1 <= p < e implies #[trigger] kix_row(ix, p) >= k by {
                assert(kix_row(ix, q0) < kix_row(ix, p));
            }
            assert(((k - 1) as u32) as int == k - 1);
            if ps[k - 1] {
                assert(gather_rows(rows, m0.push((k - 1) as u32)) =~= gather_rows(rows, m0).push(rows[k - 1]));
            }
            q0 + 1
        } else {
            // Row `k - 1` is not in the bucket.
            assert forall|p: int| q0 <= p < e implies #[trigger] kix_row(ix, p) >= k by {
                if p > q0 {
                    assert(kix_row(ix, q0) < kix_row(ix, p));
                }
            }
            if rows[k - 1][cr] == Val::Int(v) {
                let p = choose|p: int| b <= p < e && #[trigger] kix_row(ix, p) == k - 1;
                if p < q0 {
                    assert(kix_row(ix, p) < k - 1);
                } else {
                    assert(kix_row(ix, p) >= k);
                }
            }
            assert(!(t[k - 1] is True));
            q0
        }
    }
}

pub proof fn lemma_bucket_all(rows: Seq<Row>, t: Seq<Truth>, ix: KIx, ps: Seq<bool>, cr: int, v: int)
    requires
        kix_facts(ix, rows, cr, v),
        t.len() == rows.len(),
        ps.len() == rows.len(),
        rows.len() < NULL_ID,
        forall|j: int| 0 <= j < rows.len() ==> (#[trigger] t[j] is True) == (rows[j][cr] == Val::Int(v) && ps[j]),
    ensures
        keep_true(rows, t) == gather_rows(rows, bm(ix, ps, kbounds(ix, v).0, kbounds(ix, v).1)),
{
    let n = rows.len() as int;
    let q = lemma_bucket_keep(rows, t, ix, ps, cr, v, n);
    let (b, e) = kbounds(ix, v);
    if q < e {
        assert(kix_row(ix, q) >= n);
        assert(kix_row(ix, q) < rows.len());
    }
    assert(rows.take(n) =~= rows);
    assert(t.take(n) =~= t);
}

proof fn lemma_ix_one_join(lrows: Seq<Row>, rrows: Seq<Row>, w: nat, keys: Seq<i64>, nul: Seq<bool>, ix: KIx, ps: Seq<bool>,
    cr: int, t: Seq<Truth>, i: int)
    requires
        0 <= i < lrows.len(),
        keys.len() == lrows.len(),
        nul.len() == lrows.len(),
        lrows.len() < NULL_ID,
        kix_ok(ix, rrows, cr),
        ps.len() == rrows.len(),
        t.len() == rrows.len(),
        forall|j: int| 0 <= j < rrows.len() ==> (#[trigger] t[j] is True) == (!nul[i] && rrows[j][cr] == Val::Int(keys[i] as int) && ps[j]),
    ensures
        pair_rows(lrows, rrows, w, ix_one_l(keys, nul, ix, ps, i), ix_one_r(keys, nul, ix, ps, i)) == left_join_one(lrows[i], rrows, t, w),
{
    let n = rrows.len() as int;
    let l = lrows[i];
    assert((i as u32) as int == i);
    if nul[i] {
        assert forall|j: int| 0 <= j < n implies !(#[trigger] t[j] is True) by {}
        lemma_keep_skip(rrows, t, 0, n);
        assert(rrows.take(0) =~= Seq::<Row>::empty());
        assert(rrows.take(n) =~= rrows);
        assert(t.take(n) =~= t);
        assert(keep_true(rrows, t).len() == 0);
        assert(pair_rows(lrows, rrows, w, ix_one_l(keys, nul, ix, ps, i), ix_one_r(keys, nul, ix, ps, i)) =~= seq![l + null_row(w)]);
    } else {
        let v = keys[i] as int;
        assert(kix_facts(ix, rrows, cr, v));
        lemma_bucket_all(rrows, t, ix, ps, cr, v);
        let m = ixm(keys, nul, ix, ps, i);
        lemma_bm_bound(ix, ps, rrows, cr, v, kbounds(ix, v).1);
        if m.len() == 0 {
            assert(keep_true(rrows, t).len() == 0);
            assert(pair_rows(lrows, rrows, w, ix_one_l(keys, nul, ix, ps, i), ix_one_r(keys, nul, ix, ps, i)) =~= seq![l + null_row(w)]);
        } else {
            let kept = keep_true(rrows, t);
            assert(kept == gather_rows(rrows, m));
            assert forall|r: int| 0 <= r < m.len() implies #[trigger] m[r] != NULL_ID by {
                assert((m[r] as int) < n);
            }
            assert(pair_rows(lrows, rrows, w, ix_one_l(keys, nul, ix, ps, i), ix_one_r(keys, nul, ix, ps, i)) =~= kept.map_values(|r: Row| l + r));
        }
    }
}

proof fn lemma_ix_range_ok(keys: Seq<i64>, nul: Seq<bool>, ix: KIx, rows: Seq<Row>, cr: int, ps: Seq<bool>, lo: int, hi: int)
    requires
        ix_in(keys, nul, ix, rows, cr, ps),
        0 <= lo,
        hi <= keys.len(),
    ensures
        ix_range_l(keys, nul, ix, ps, lo, hi).len() == ix_range_r(keys, nul, ix, ps, lo, hi).len(),
        forall|r: int| 0 <= r < ix_range_l(keys, nul, ix, ps, lo, hi).len() ==>
            lo <= (#[trigger] ix_range_l(keys, nul, ix, ps, lo, hi)[r] as int) < hi,
        forall|r: int| 0 <= r < ix_range_r(keys, nul, ix, ps, lo, hi).len() ==>
            #[trigger] ix_range_r(keys, nul, ix, ps, lo, hi)[r] == NULL_ID || (ix_range_r(keys, nul, ix, ps, lo, hi)[r] as int) < rows.len(),
    decreases hi - lo,
{
    if hi > lo {
        lemma_ix_range_ok(keys, nul, ix, rows, cr, ps, lo, hi - 1);
        let i = hi - 1;
        if !nul[i] {
            let v = keys[i] as int;
            assert(kix_facts(ix, rows, cr, v));
            lemma_bm_bound(ix, ps, rows, cr, v, kbounds(ix, v).1);
        }
        let a = ix_range_l(keys, nul, ix, ps, lo, i);
        let b = ix_range_r(keys, nul, ix, ps, lo, i);
        let oa = ix_one_l(keys, nul, ix, ps, i);
        let ob = ix_one_r(keys, nul, ix, ps, i);
        assert forall|r: int| 0 <= r < (a + oa).len() implies lo <= (#[trigger] (a + oa)[r] as int) < hi by {
            if r >= a.len() {
                assert(oa[r - a.len()] == i as u32);
            }
        }
        assert forall|r: int| 0 <= r < (b + ob).len() implies
            #[trigger] (b + ob)[r] == NULL_ID || ((b + ob)[r] as int) < rows.len() by {
            if r >= b.len() {
                assert((b + ob)[r] == ob[r - b.len()]);
            }
        }
    }
}

proof fn lemma_ix_range_split(keys: Seq<i64>, nul: Seq<bool>, ix: KIx, ps: Seq<bool>, lo: int, mid: int, hi: int)
    requires lo <= mid <= hi,
    ensures
        ix_range_l(keys, nul, ix, ps, lo, mid) + ix_range_l(keys, nul, ix, ps, mid, hi) == ix_range_l(keys, nul, ix, ps, lo, hi),
        ix_range_r(keys, nul, ix, ps, lo, mid) + ix_range_r(keys, nul, ix, ps, mid, hi) == ix_range_r(keys, nul, ix, ps, lo, hi),
    decreases hi - mid,
{
    if mid < hi {
        lemma_ix_range_split(keys, nul, ix, ps, lo, mid, hi - 1);
        let a = ix_range_l(keys, nul, ix, ps, lo, mid);
        let b = ix_range_l(keys, nul, ix, ps, mid, hi - 1);
        assert((a + b) + ix_one_l(keys, nul, ix, ps, hi - 1) =~= a + (b + ix_one_l(keys, nul, ix, ps, hi - 1)));
        let c = ix_range_r(keys, nul, ix, ps, lo, mid);
        let d = ix_range_r(keys, nul, ix, ps, mid, hi - 1);
        assert((c + d) + ix_one_r(keys, nul, ix, ps, hi - 1) =~= c + (d + ix_one_r(keys, nul, ix, ps, hi - 1)));
    } else {
        assert(ix_range_l(keys, nul, ix, ps, lo, mid) + Seq::<u32>::empty() =~= ix_range_l(keys, nul, ix, ps, lo, mid));
        assert(ix_range_r(keys, nul, ix, ps, lo, mid) + Seq::<u32>::empty() =~= ix_range_r(keys, nul, ix, ps, lo, mid));
    }
}

proof fn lemma_ix_range_join(lrows: Seq<Row>, rrows: Seq<Row>, w: nat, keys: Seq<i64>, nul: Seq<bool>, ix: KIx, ps: Seq<bool>,
    cr: int, tm: Seq<Seq<Truth>>, k: int)
    requires
        ix_in(keys, nul, ix, rrows, cr, ps),
        keys.len() == lrows.len(),
        tm.len() == lrows.len(),
        forall|i: int| 0 <= i < tm.len() ==> (#[trigger] tm[i]).len() == rrows.len(),
        forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() ==>
            (#[trigger] tm[i][j] is True) == (!nul[i] && rrows[j][cr] == Val::Int(keys[i] as int) && ps[j]),
        0 <= k <= lrows.len(),
    ensures
        pair_rows(lrows, rrows, w, ix_range_l(keys, nul, ix, ps, 0, k), ix_range_r(keys, nul, ix, ps, 0, k))
            == left_join_rows(lrows.take(k), rrows, tm.take(k), w),
    decreases k,
{
    if k == 0 {
        assert(lrows.take(0) =~= Seq::<Row>::empty());
        assert(pair_rows(lrows, rrows, w, ix_range_l(keys, nul, ix, ps, 0, 0), ix_range_r(keys, nul, ix, ps, 0, 0)) =~= Seq::<Row>::empty());
    } else {
        lemma_ix_range_join(lrows, rrows, w, keys, nul, ix, ps, cr, tm, k - 1);
        lemma_ix_range_ok(keys, nul, ix, rrows, cr, ps, 0, k - 1);
        lemma_pair_rows_add(lrows, rrows, w, ix_range_l(keys, nul, ix, ps, 0, k - 1), ix_range_r(keys, nul, ix, ps, 0, k - 1),
            ix_one_l(keys, nul, ix, ps, k - 1), ix_one_r(keys, nul, ix, ps, k - 1));
        let t = tm[k - 1];
        assert forall|j: int| 0 <= j < rrows.len() implies (#[trigger] t[j] is True)
            == (!nul[k - 1] && rrows[j][cr] == Val::Int(keys[k - 1] as int) && ps[j]) by {
            assert(tm[k - 1][j] == t[j]);
        }
        lemma_ix_one_join(lrows, rrows, w, keys, nul, ix, ps, cr, t, k - 1);
        let li = lrows.take(k);
        let ti = tm.take(k);
        assert(li.drop_last() =~= lrows.take(k - 1));
        assert(ti.drop_last() =~= tm.take(k - 1));
        assert(li.last() == lrows[k - 1]);
        assert(ti.last() == t);
    }
}

// ------------------------------------------------------------------------------------------- left keys

/// Where the probe reads the left keys: precomputed keys with NULL flags, or an integer column of the left base input
/// (with its length) at the left ids (`NULL_ID`: a NULL key).
pub enum KeySrc {
    Pre(Arc<Vec<i64>>, Arc<Vec<bool>>),
    C32(&'static [i32], usize, Arc<Vec<u32>>),
    C64(&'static [i64], usize, Arc<Vec<u32>>),
}

pub open spec fn ks_len(s: KeySrc) -> nat {
    match s {
        KeySrc::Pre(v, _) => (*v)@.len(),
        KeySrc::C32(_, _, ids) => (*ids)@.len(),
        KeySrc::C64(_, _, ids) => (*ids)@.len(),
    }
}

pub open spec fn ks_key(s: KeySrc, i: int) -> i64 {
    match s {
        KeySrc::Pre(v, _) => (*v)@[i],
        KeySrc::C32(c, _, ids) => if (*ids)@[i] == NULL_ID { 0 } else { c@[(*ids)@[i] as int] as i64 },
        KeySrc::C64(c, _, ids) => if (*ids)@[i] == NULL_ID { 0 } else { c@[(*ids)@[i] as int] },
    }
}

pub open spec fn ks_nul(s: KeySrc, i: int) -> bool {
    match s {
        KeySrc::Pre(_, n) => (*n)@[i],
        KeySrc::C32(_, _, ids) => (*ids)@[i] == NULL_ID,
        KeySrc::C64(_, _, ids) => (*ids)@[i] == NULL_ID,
    }
}

pub open spec fn ks_wf(s: KeySrc) -> bool {
    match s {
        KeySrc::Pre(v, n) => (*v)@.len() == (*n)@.len(),
        KeySrc::C32(c, cl, ids) => c@.len() == cl
            && forall|i: int| 0 <= i < (*ids)@.len() ==> #[trigger] (*ids)@[i] == NULL_ID || ((*ids)@[i] as int) < cl,
        KeySrc::C64(c, cl, ids) => c@.len() == cl
            && forall|i: int| 0 <= i < (*ids)@.len() ==> #[trigger] (*ids)@[i] == NULL_ID || ((*ids)@[i] as int) < cl,
    }
}

pub open spec fn ks_keys(s: KeySrc) -> Seq<i64> {
    Seq::new(ks_len(s), |i: int| ks_key(s, i))
}

pub open spec fn ks_nuls(s: KeySrc) -> Seq<bool> {
    Seq::new(ks_len(s), |i: int| ks_nul(s, i))
}

pub fn ks_clone(s: &KeySrc) -> (r: KeySrc)
    ensures ks_len(r) == ks_len(*s), ks_keys(r) == ks_keys(*s), ks_nuls(r) == ks_nuls(*s), ks_wf(r) == ks_wf(*s),
{
    match s {
        KeySrc::Pre(v, n) => KeySrc::Pre(v.clone(), n.clone()),
        KeySrc::C32(c, cl, ids) => KeySrc::C32(*c, *cl, ids.clone()),
        KeySrc::C64(c, cl, ids) => KeySrc::C64(*c, *cl, ids.clone()),
    }
}

pub fn ks_count(s: &KeySrc) -> (n: usize)
    ensures n == ks_len(*s),
{
    match s {
        KeySrc::Pre(v, _) => v.len(),
        KeySrc::C32(_, _, ids) => ids.len(),
        KeySrc::C64(_, _, ids) => ids.len(),
    }
}

pub fn key_at(s: &KeySrc, i: usize) -> (r: (i64, bool))
    requires
        ks_wf(*s),
        i < ks_len(*s),
    ensures
        r.0 == ks_keys(*s)[i as int],
        r.1 == ks_nuls(*s)[i as int],
    no_unwind
{
    match s {
        KeySrc::Pre(v, n) => (v[i], n[i]),
        KeySrc::C32(c, _, ids) => {
            let id = ids[i];
            if id == NULL_ID {
                (0, true)
            } else {
                (c[id as usize] as i64, false)
            }
        },
        KeySrc::C64(c, _, ids) => {
            let id = ids[i];
            if id == NULL_ID {
                (0, true)
            } else {
                (c[id as usize], false)
            }
        },
    }
}

// ------------------------------------------------------------------------------------------- probing

/// The pairs of left rows `lo .. hi` written to the slots `0 .. k` of `ol` (left ids: indices, or `lcol`'s ids when
/// `mapped`) and `orr` (right rows or `NULL_ID`); returns `(k, ok)`, `ok == false`: the buffers were too small.
fn ix_probe_range(ks: &KeySrc, Ghost(keys): Ghost<Seq<i64>>, Ghost(nul): Ghost<Seq<bool>>, ix: &KIx, Ghost(rows): Ghost<Seq<Row>>,
    Ghost(cr): Ghost<int>, has: bool, flags: &Vec<Vec<u64>>, Ghost(ps): Ghost<Seq<bool>>, lcol: &Vec<u32>, mapped: bool, lo: usize,
    hi: usize, ol: &mut Vec<u32>, orr: &mut Vec<u32>) -> (r: (usize, bool))
    requires
        ks_wf(*ks),
        keys == ks_keys(*ks),
        nul == ks_nuls(*ks),
        ix_in(keys, nul, *ix, rows, cr, ps),
        flags_ok(has, flags@, ps),
        lo <= hi <= keys.len(),
        mapped ==> lcol@.len() == keys.len(),
        old(ol)@.len() == old(orr)@.len(),
    ensures
        final(ol)@.len() == old(ol)@.len(),
        final(orr)@.len() == old(orr)@.len(),
        r.1 ==> r.0 <= final(ol)@.len()
            && final(ol)@.subrange(0, r.0 as int) == emit(mapped, lcol@, ix_range_l(keys, nul, *ix, ps, lo as int, hi as int))
            && final(orr)@.subrange(0, r.0 as int) == ix_range_r(keys, nul, *ix, ps, lo as int, hi as int),
    no_unwind
{
    let cap = ol.len();
    let ghost mut gl: Seq<u32> = Seq::empty();
    let ghost mut gr: Seq<u32> = Seq::empty();
    let mut k: usize = 0;
    proof {
        assert(ol@.subrange(0, 0) =~= emit(mapped, lcol@, gl));
        assert(orr@.subrange(0, 0) =~= gr);
    }
    let mut i: usize = lo;
    while i < hi
        invariant
            ks_wf(*ks),
            keys == ks_keys(*ks),
            nul == ks_nuls(*ks),
            ix_in(keys, nul, *ix, rows, cr, ps),
            flags_ok(has, flags@, ps),
            lo <= i <= hi,
            hi <= keys.len(),
            mapped ==> lcol@.len() == keys.len(),
            ol@.len() == cap,
            orr@.len() == cap,
            cap == old(ol)@.len(),
            cap == old(orr)@.len(),
            k <= cap,
            gl == ix_range_l(keys, nul, *ix, ps, lo as int, i as int),
            gr == ix_range_r(keys, nul, *ix, ps, lo as int, i as int),
            ol@.subrange(0, k as int) == emit(mapped, lcol@, gl),
            orr@.subrange(0, k as int) == gr,
        decreases hi - i,
    {
        let xl: u32 = if mapped { lcol[i] } else { i as u32 };
        proof {
            assert(emit1(mapped, lcol@, i as u32) == xl);
        }
        let (kv, kn) = key_at(ks, i);
        let ghost gl0 = gl;
        let ghost gr0 = gr;
        let ghost mut b0: int = 0;
        let ghost mut pend: int = 0;
        let mut any = false;
        if !kn {
            let (b, e) = kix_range(ix, kv, Ghost(rows), Ghost(cr));
            proof {
                b0 = b as int;
                pend = b as int;
                assert(gl =~= gl0 + Seq::new(bm(*ix, ps, b as int, b as int).len(), |_r: int| i as u32));
                assert(gr =~= gr0 + bm(*ix, ps, b as int, b as int));
            }
            let mut p: usize = b;
            while p < e
                invariant
                    ix_in(keys, nul, *ix, rows, cr, ps),
                    flags_ok(has, flags@, ps),
                    lo <= i < hi,
                    hi <= keys.len(),
                    mapped ==> lcol@.len() == keys.len(),
                    !nul[i as int],
                    kv == keys[i as int],
                    (b as int, e as int) == kbounds(*ix, keys[i as int] as int),
                    kix_facts(*ix, rows, cr, keys[i as int] as int),
                    b <= p <= e,
                    e <= rows.len(),
                    b0 == b as int,
                    emit1(mapped, lcol@, i as u32) == xl,
                    ol@.len() == cap,
                    orr@.len() == cap,
                    cap == old(ol)@.len(),
                    cap == old(orr)@.len(),
                    k <= cap,
                    gl == gl0 + Seq::new(bm(*ix, ps, b as int, p as int).len(), |_r: int| i as u32),
                    gr == gr0 + bm(*ix, ps, b as int, p as int),
                    any == (bm(*ix, ps, b as int, p as int).len() > 0),
                    ol@.subrange(0, k as int) == emit(mapped, lcol@, gl),
                    orr@.subrange(0, k as int) == gr,
                decreases e - p,
            {
                proof {
                    assert(0 <= kix_row(*ix, p as int) < rows.len());
                }
                let r = kix_row_exec(ix, p);
                let pass = flag_at(has, flags, Ghost(ps), r);
                proof {
                    lemma_bm_step(*ix, ps, b as int, p as int);
                }
                if pass {
                    if k >= cap {
                        return (0, false);
                    }
                    proof {
                        let m0 = bm(*ix, ps, b as int, p as int);
                        assert((r as u32) as int == r as int);
                        lemma_emit_push(mapped, lcol@, gl, i as u32);
                        lemma_put_prefix(ol@, k as int, xl);
                        lemma_put_prefix(orr@, k as int, r as u32);
                        assert(Seq::new(m0.push(r as u32).len(), |_r: int| i as u32) =~= Seq::new(m0.len(), |_r: int| i as u32).push(i as u32));
                        assert(gl0 + Seq::new(m0.len(), |_r: int| i as u32).push(i as u32)
                            =~= (gl0 + Seq::new(m0.len(), |_r: int| i as u32)).push(i as u32));
                        assert(gr0 + m0.push(r as u32) =~= (gr0 + m0).push(r as u32));
                        gl = gl.push(i as u32);
                        gr = gr.push(r as u32);
                    }
                    put(ol, k, xl);
                    put(orr, k, r as u32);
                    k = k + 1;
                    any = true;
                }
                p = p + 1;
            }
            proof {
                pend = e as int;
            }
        }
        // Here `gl`, `gr` are the old pairs and the matches of row `i`; `any` tells whether there is one.
        if !any {
            if k >= cap {
                return (0, false);
            }
            proof {
                lemma_emit_push(mapped, lcol@, gl0, i as u32);
                lemma_put_prefix(ol@, k as int, xl);
                lemma_put_prefix(orr@, k as int, NULL_ID);
                assert(ixm(keys, nul, *ix, ps, i as int).len() == 0);
                assert(gl =~= gl0);
                assert(gr =~= gr0);
                assert(ix_one_r(keys, nul, *ix, ps, i as int) == seq![NULL_ID]);
                assert(ix_one_l(keys, nul, *ix, ps, i as int) =~= seq![i as u32]);
                gl = gl0.push(i as u32);
                gr = gr0.push(NULL_ID);
                assert(gl =~= gl0 + ix_one_l(keys, nul, *ix, ps, i as int));
                assert(gr =~= gr0 + ix_one_r(keys, nul, *ix, ps, i as int));
            }
            put(ol, k, xl);
            put(orr, k, NULL_ID);
            k = k + 1;
        } else {
            proof {
                assert(!nul[i as int]);
                assert(ixm(keys, nul, *ix, ps, i as int) == bm(*ix, ps, b0, pend));
                assert(ix_one_r(keys, nul, *ix, ps, i as int) == ixm(keys, nul, *ix, ps, i as int));
                assert(ix_one_l(keys, nul, *ix, ps, i as int) =~= Seq::new(ixm(keys, nul, *ix, ps, i as int).len(), |_r: int| i as u32));
            }
        }
        proof {
            assert(gl == ix_range_l(keys, nul, *ix, ps, lo as int, i + 1));
            assert(gr == ix_range_r(keys, nul, *ix, ps, lo as int, i + 1));
        }
        i = i + 1;
    }
    (k, true)
}

/// One probe task: the pairs of left rows `lo .. hi` into its preallocated buffers (output `(lbuf, rbuf, k, ok)`).
pub struct IxProbeTask {
    pub ks: KeySrc,
    pub keys: Ghost<Seq<i64>>,
    pub nul: Ghost<Seq<bool>>,
    pub ix: KIx,
    pub rows: Ghost<Seq<Row>>,
    pub cr: Ghost<int>,
    pub has: bool,
    pub flags: Arc<Vec<Vec<u64>>>,
    pub ps: Ghost<Seq<bool>>,
    pub lcol: Arc<Vec<u32>>,
    pub mapped: bool,
    pub lo: usize,
    pub hi: usize,
    pub lbuf: Vec<u32>,
    pub rbuf: Vec<u32>,
}

impl WorkerTask for IxProbeTask {
    type Output = (Vec<u32>, Vec<u32>, usize, bool);

    open spec fn pre(&self) -> bool {
        &&& ks_wf(self.ks)
        &&& self.keys@ == ks_keys(self.ks)
        &&& self.nul@ == ks_nuls(self.ks)
        &&& ix_in(self.keys@, self.nul@, self.ix, self.rows@, self.cr@, self.ps@)
        &&& flags_ok(self.has, (*self.flags)@, self.ps@)
        &&& self.lo <= self.hi <= self.keys@.len()
        &&& self.mapped ==> (*self.lcol)@.len() == self.keys@.len()
        &&& self.lbuf@.len() == self.rbuf@.len()
    }

    open spec fn post(&self, out: (Vec<u32>, Vec<u32>, usize, bool)) -> bool {
        out.3 ==> {
            &&& out.2 <= out.0@.len()
            &&& out.2 <= out.1@.len()
            &&& out.0@.subrange(0, out.2 as int) == emit(self.mapped, (*self.lcol)@,
                    ix_range_l(self.keys@, self.nul@, self.ix, self.ps@, self.lo as int, self.hi as int))
            &&& out.1@.subrange(0, out.2 as int) == ix_range_r(self.keys@, self.nul@, self.ix, self.ps@, self.lo as int, self.hi as int)
        }
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<u32>, Vec<u32>, usize, bool)) {
        let IxProbeTask { ks, keys, nul, ix, rows, cr, has, flags, ps, lcol, mapped, lo, hi, lbuf, rbuf } = self;
        let mut lb = lbuf;
        let mut rb = rbuf;
        let (k, ok) = ix_probe_range(&ks, keys, nul, &ix, rows, cr, has, &*flags, ps, &*lcol, mapped, lo, hi, &mut lb, &mut rb);
        (lb, rb, k, ok)
    }
}

/// One bound task: the output slots of left rows `lo .. hi` (per row its bucket size, at least 1), capped above
/// `PROBE_MAX_OUT`. A sizing hint only: a probe task whose buffer is too small fails.
pub struct IxBoundTask {
    pub ks: KeySrc,
    pub ix: KIx,
    pub rows: Ghost<Seq<Row>>,
    pub cr: Ghost<int>,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for IxBoundTask {
    type Output = u64;

    open spec fn pre(&self) -> bool {
        &&& ks_wf(self.ks)
        &&& kix_ok(self.ix, self.rows@, self.cr@)
        &&& self.lo <= self.hi <= ks_len(self.ks)
    }

    open spec fn post(&self, out: u64) -> bool {
        out <= PROBE_MAX_OUT + 1
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: u64) {
        let IxBoundTask { ks, ix, rows, cr, lo, hi } = self;
        let mut s: u64 = 0;
        let mut i: usize = lo;
        while i < hi
            invariant
                ks_wf(ks),
                kix_ok(ix, rows@, cr@),
                hi <= ks_len(ks),
                i <= hi,
                s <= PROBE_MAX_OUT,
            decreases hi - i,
        {
            let (kv, kn) = key_at(&ks, i);
            let c: u64 = if kn {
                1
            } else {
                let (b, e) = kix_range(&ix, kv, rows, cr);
                if e > b { (e - b) as u64 } else { 1 }
            };
            if c > PROBE_MAX_OUT - s {
                return PROBE_MAX_OUT + 1;
            }
            s = s + c;
            i = i + 1;
        }
        s
    }
}

pub open spec fn flat(parts: Seq<Vec<u32>>, lens: Seq<usize>, k: int) -> Seq<u32>
    decreases k,
{
    if k <= 0 { Seq::empty() } else { flat(parts, lens, k - 1) + parts[k - 1]@.subrange(0, lens[k - 1] as int) }
}

proof fn lemma_flat_mono(parts: Seq<Vec<u32>>, lens: Seq<usize>, a: int, b: int)
    requires
        0 <= a <= b <= parts.len(),
        lens.len() == parts.len(),
        forall|q: int| 0 <= q < parts.len() ==> (#[trigger] lens[q] as int) <= parts[q]@.len(),
    ensures
        flat(parts, lens, a).len() <= flat(parts, lens, b).len(),
    decreases b - a,
{
    if a < b {
        lemma_flat_mono(parts, lens, a, b - 1);
    }
}

/// `dst[off .. off + k] = src[0 .. k]`, the rest of `dst` unchanged (a loop the compiler vectorizes: both vectors
/// are locals of the caller).
fn copy_into(dst: &mut Vec<u32>, off: usize, src: &Vec<u32>, k: usize)
    requires
        k <= src@.len(),
        off + k <= old(dst)@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        final(dst)@.subrange(0, off as int) == old(dst)@.subrange(0, off as int),
        final(dst)@.subrange(off as int, off + k) == src@.subrange(0, k as int),
    no_unwind
{
    let ghost d0 = dst@;
    let _dl = dst.len();
    let mut j: usize = 0;
    while j < k
        invariant
            _dl == d0.len(),
            k <= src@.len(),
            off + k <= d0.len(),
            dst@.len() == d0.len(),
            j <= k,
            dst@.subrange(0, off as int) == d0.subrange(0, off as int),
            forall|y: int| 0 <= y < j ==> #[trigger] dst@[off + y] == src@[y],
        decreases k - j,
    {
        let ghost dd = dst@;
        put(dst, off + j, src[j]);
        proof {
            assert(dst@.subrange(0, off as int) =~= dd.subrange(0, off as int));
        }
        j = j + 1;
    }
    proof {
        assert forall|y: int| 0 <= y < k implies #[trigger] dst@.subrange(off as int, off + k)[y] == src@.subrange(0, k as int)[y] by {
            assert(dst@[off + y] == src@[y]);
        }
        assert(dst@.subrange(off as int, off + k) =~= src@.subrange(0, k as int));
    }
}

/// One concatenation task: the prefixes of the parts into one preallocated vector of their total length. Each part
/// is swapped into the local `tmp` (an empty vector of the task) while it is copied, and swapped back.
pub struct CatTask {
    pub parts: Vec<Vec<u32>>,
    pub lens: Vec<usize>,
    pub np: usize,
    pub dst: Vec<u32>,
    pub tmp: Vec<u32>,
}

impl WorkerTask for CatTask {
    type Output = Vec<u32>;

    open spec fn pre(&self) -> bool {
        &&& self.parts@.len() == self.np
        &&& self.lens@.len() == self.np
        &&& forall|q: int| 0 <= q < self.np ==> (#[trigger] self.lens@[q] as int) <= self.parts@[q]@.len()
        &&& self.dst@.len() == flat(self.parts@, self.lens@, self.np as int).len()
    }

    open spec fn post(&self, out: Vec<u32>) -> bool {
        out@ == flat(self.parts@, self.lens@, self.np as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.np as u64)
    }

    fn run(self) -> (out: Vec<u32>) {
        let CatTask { parts, lens, np, dst, tmp } = self;
        let ghost p0 = parts@;
        let ghost total = dst@.len();
        let mut parts = parts;
        let mut dst = dst;
        let mut tmp = tmp;
        let _dl = dst.len();
        let mut off: usize = 0;
        proof {
            assert(dst@.subrange(0, 0) =~= flat(p0, lens@, 0));
        }
        let mut q: usize = 0;
        while q < np
            invariant
                parts@ == p0,
                p0.len() == np,
                lens@.len() == np,
                forall|x: int| 0 <= x < np ==> (#[trigger] lens@[x] as int) <= p0[x]@.len(),
                total == flat(p0, lens@, np as int).len(),
                dst@.len() == total,
                _dl == total,
                q <= np,
                off as int == flat(p0, lens@, q as int).len(),
                dst@.subrange(0, off as int) == flat(p0, lens@, q as int),
            decreases np - q,
        {
            let k = lens[q];
            proof {
                lemma_flat_mono(p0, lens@, q + 1, np as int);
                assert(flat(p0, lens@, q + 1) == flat(p0, lens@, q as int) + p0[q as int]@.subrange(0, k as int));
            }
            let ghost d0 = dst@;
            let ghost t0 = tmp;
            core::mem::swap(&mut parts[q], &mut tmp);
            proof {
                assert(tmp == p0[q as int]);
            }
            copy_into(&mut dst, off, &tmp, k);
            core::mem::swap(&mut parts[q], &mut tmp);
            proof {
                assert(parts@ =~= p0);
                assert(dst@.subrange(0, off + k) =~= d0.subrange(0, off as int) + p0[q as int]@.subrange(0, k as int)) by {
                    assert(dst@.subrange(0, off + k) =~= dst@.subrange(0, off as int) + dst@.subrange(off as int, off + k));
                }
            }
            off = off + k;
            q = q + 1;
        }
        proof {
            assert(dst@ =~= dst@.subrange(0, off as int));
        }
        dst
    }
}

proof fn lemma_flat_ranges(lparts: Seq<Vec<u32>>, rparts: Seq<Vec<u32>>, lens: Seq<usize>, keys: Seq<i64>, nul: Seq<bool>, ix: KIx,
    ps: Seq<bool>, mapped: bool, lc: Seq<u32>, size: int, nt: int, nl: int, q: int)
    requires
        lparts.len() == nt,
        rparts.len() == nt,
        lens.len() == nt,
        1 <= nt,
        0 <= size,
        size * nt <= nl,
        0 <= q <= nt,
        forall|j: int| 0 <= j < nt ==> lparts[j]@.subrange(0, lens[j] as int) == #[trigger] emit(mapped, lc,
            ix_range_l(keys, nul, ix, ps, chunk_lo(j, size, nt, nl), chunk_lo(j + 1, size, nt, nl))),
        forall|j: int| 0 <= j < nt ==> rparts[j]@.subrange(0, lens[j] as int) == #[trigger]
            ix_range_r(keys, nul, ix, ps, chunk_lo(j, size, nt, nl), chunk_lo(j + 1, size, nt, nl)),
    ensures
        flat(lparts, lens, q) == emit(mapped, lc, ix_range_l(keys, nul, ix, ps, 0, chunk_lo(q, size, nt, nl))),
        flat(rparts, lens, q) == ix_range_r(keys, nul, ix, ps, 0, chunk_lo(q, size, nt, nl)),
    decreases q,
{
    if q == 0 {
        assert(0 * size == 0) by (nonlinear_arith);
        assert(ix_range_l(keys, nul, ix, ps, 0, 0) =~= Seq::<u32>::empty());
        assert(ix_range_r(keys, nul, ix, ps, 0, 0) =~= Seq::<u32>::empty());
        assert(emit(mapped, lc, Seq::<u32>::empty()) =~= Seq::<u32>::empty());
    } else {
        lemma_flat_ranges(lparts, rparts, lens, keys, nul, ix, ps, mapped, lc, size, nt, nl, q - 1);
        lemma_cbnd(q - 1, size, nt, nl);
        if q - 1 > 0 {
            lemma_cbnd(0, size, nt, nl);
        }
        assert(0 <= chunk_lo(q - 1, size, nt, nl)) by {
            if q - 1 < nt {
                assert((q - 1) * size >= 0) by (nonlinear_arith) requires q - 1 >= 0, size >= 0;
            }
        }
        let a = chunk_lo(q - 1, size, nt, nl);
        let b = chunk_lo(q, size, nt, nl);
        lemma_ix_range_split(keys, nul, ix, ps, 0, a, b);
        lemma_emit_add(mapped, lc, ix_range_l(keys, nul, ix, ps, 0, a), ix_range_l(keys, nul, ix, ps, a, b));
        let jj = q - 1;
        assert(lparts[jj]@.subrange(0, lens[jj] as int) == emit(mapped, lc, ix_range_l(keys, nul, ix, ps, a, b)));
        assert(rparts[jj]@.subrange(0, lens[jj] as int) == ix_range_r(keys, nul, ix, ps, a, b));
    }
}

/// The pairs of every left row as emitted ids, probed in contiguous left chunks on up to `workers` tasks (one chunk on
/// the calling thread for small inputs or one worker) and concatenated in left order by two tasks, one per column
/// (`None`: a bound was reached).
fn ix_probe(ks: KeySrc, Ghost(keys): Ghost<Seq<i64>>, Ghost(nul): Ghost<Seq<bool>>, ix: KIx, Ghost(rows): Ghost<Seq<Row>>,
    Ghost(cr): Ghost<int>, has: bool, flags: Vec<Vec<u64>>, Ghost(ps): Ghost<Seq<bool>>, lcol: Arc<Vec<u32>>, mapped: bool,
    workers: usize, dispatch: &mut Dispatch) -> (r: Option<(Vec<u32>, Vec<u32>)>)
    requires
        ks_wf(ks),
        keys == ks_keys(ks),
        nul == ks_nuls(ks),
        ix_in(keys, nul, ix, rows, cr, ps),
        flags_ok(has, flags@, ps),
        mapped ==> (*lcol)@.len() == keys.len(),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(p) ==> p.0@ == emit(mapped, (*lcol)@, ix_range_l(keys, nul, ix, ps, 0, keys.len() as int))
            && p.1@ == ix_range_r(keys, nul, ix, ps, 0, keys.len() as int),
{
    let ghost lc = (*lcol)@;
    let nl = ks_count(&ks);
    let fa = Arc::new(flags);
    let mut nt: usize = 1;
    if workers > 1 && nl >= 2 * PROBE_MIN_ROWS {
        nt = nl / PROBE_MIN_ROWS;
        if nt > workers {
            nt = workers;
        }
    }
    let size = nl / nt;
    proof {
        assert(size * nt <= nl) by (nonlinear_arith) requires size == nl / nt, nt >= 1;
    }
    // Pass 1: output bounds per chunk.
    let mut btasks: Vec<IxBoundTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= nl,
            nl == keys.len(),
            ks_wf(ks),
            keys == ks_keys(ks),
            nul == ks_nuls(ks),
            ix_in(keys, nul, ix, rows, cr, ps),
            btasks@.len() == i,
            forall|q: int| 0 <= q < i ==> (#[trigger] btasks@[q]).pre(),
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, nl as int);
            assert(i * size <= nl) by (nonlinear_arith) requires i < nt, size * nt <= nl, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= nl) by (nonlinear_arith) requires i + 1 < nt, size * nt <= nl, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { nl } else { lo + size };
        let task = IxBoundTask { ks: ks_clone(&ks), ix, rows: Ghost(rows), cr: Ghost(cr), lo, hi };
        btasks.push(task);
        i = i + 1;
    }
    let bounds: Vec<u64> = if nt == 1 {
        let mut tk = btasks;
        let t0 = tk.remove(0);
        let o = t0.run();
        let mut v: Vec<u64> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, btasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    if bounds.len() != nt {
        return None;
    }
    // Pass 2: the pairs into buffers of the bounds.
    let mut tasks: Vec<IxProbeTask> = Vec::new();
    let mut total: u64 = 0;
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= nl,
            nl == keys.len(),
            bounds@.len() == nt,
            ks_wf(ks),
            keys == ks_keys(ks),
            nul == ks_nuls(ks),
            lc == (*lcol)@,
            ix_in(keys, nul, ix, rows, cr, ps),
            flags_ok(has, (*fa)@, ps),
            mapped ==> lc.len() == keys.len(),
            total <= PROBE_MAX_OUT,
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& tasks@[q].keys@ == keys
                &&& tasks@[q].nul@ == nul
                &&& tasks@[q].ix == ix
                &&& tasks@[q].ps@ == ps
                &&& (*tasks@[q].lcol)@ == lc
                &&& tasks@[q].mapped == mapped
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, nl as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, nl as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, nl as int);
            assert(i * size <= nl) by (nonlinear_arith) requires i < nt, size * nt <= nl, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= nl) by (nonlinear_arith) requires i + 1 < nt, size * nt <= nl, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { nl } else { lo + size };
        proof {
            assert(lo as int == chunk_lo(i as int, size as int, nt as int, nl as int));
            assert(hi as int == chunk_lo(i + 1, size as int, nt as int, nl as int));
        }
        let slots = bounds[i];
        if slots > PROBE_MAX_OUT - total {
            return None;
        }
        total = total + slots;
        let task = IxProbeTask {
            ks: ks_clone(&ks),
            keys: Ghost(keys),
            nul: Ghost(nul),
            ix,
            rows: Ghost(rows),
            cr: Ghost(cr),
            has,
            flags: fa.clone(),
            ps: Ghost(ps),
            lcol: lcol.clone(),
            mapped,
            lo,
            hi,
            lbuf: vec![0u32; slots as usize],
            rbuf: vec![0u32; slots as usize],
        };
        proof {
            assert(task.pre());
        }
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs: Vec<(Vec<u32>, Vec<u32>, usize, bool)> = if nt == 1 {
        let mut tk = tasks;
        let t0 = tk.remove(0);
        let o = t0.run();
        let mut v: Vec<(Vec<u32>, Vec<u32>, usize, bool)> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    if nt == 1 {
        // One chunk: its buffers are the result.
        let mut outs1 = outs;
        let (mut l0, mut r0, k0, ok0) = outs1.remove(0);
        if !ok0 {
            return None;
        }
        proof {
            assert(ts[0].post((l0, r0, k0, ok0)));
            assert(chunk_lo(0, size as int, nt as int, nl as int) == 0);
            assert(chunk_lo(1, size as int, nt as int, nl as int) == nl);
        }
        l0.truncate(k0);
        r0.truncate(k0);
        return Some((l0, r0));
    }
    let mut outs = outs;
    let ghost o0 = outs@;
    let mut lparts: Vec<Vec<u32>> = Vec::new();
    let mut rparts: Vec<Vec<u32>> = Vec::new();
    let mut lens: Vec<usize> = Vec::new();
    let mut sum: usize = 0;
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            o0.len() == nt,
            ts.len() == nt,
            outs@.len() == nt - q,
            forall|x: int| 0 <= x < nt - q ==> #[trigger] outs@[x] == o0[x + q],
            forall|j: int| 0 <= j < nt ==> (#[trigger] ts[j]).post(o0[j]),
            lparts@.len() == q,
            rparts@.len() == q,
            lens@.len() == q,
            forall|j: int| 0 <= j < q ==> {
                &&& #[trigger] lparts@[j] == o0[j].0
                &&& rparts@[j] == o0[j].1
                &&& lens@[j] == o0[j].2
                &&& o0[j].3
            },
            sum as int == flat(lparts@, lens@, q as int).len(),
            sum as int == flat(rparts@, lens@, q as int).len(),
            sum <= PROBE_MAX_OUT,
        decreases nt - q,
    {
        let (lb, rb, k, ok) = outs.remove(0);
        proof {
            assert((lb, rb, k, ok) == o0[q as int]);
        }
        if !ok {
            return None;
        }
        if k > lb.len() || k > rb.len() || k > PROBE_MAX_OUT as usize - sum {
            return None;
        }
        let ghost lp0 = lparts@;
        let ghost rp0 = rparts@;
        let ghost ln0 = lens@;
        lparts.push(lb);
        rparts.push(rb);
        lens.push(k);
        proof {
            assert(flat(lparts@, lens@, q as int) == flat(lp0, ln0, q as int)) by {
                lemma_flat_prefix(lparts@, lens@, lp0, ln0, q as int);
            }
            assert(flat(rparts@, lens@, q as int) == flat(rp0, ln0, q as int)) by {
                lemma_flat_prefix(rparts@, lens@, rp0, ln0, q as int);
            }
            assert(lparts@[q as int]@.subrange(0, k as int).len() == k);
        }
        sum = sum + k;
        q = q + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < nt implies (#[trigger] lens@[j] as int) <= lparts@[j]@.len() by {
            assert(ts[j].post(o0[j]));
        }
        assert forall|j: int| 0 <= j < nt implies lparts@[j]@.subrange(0, lens@[j] as int) == #[trigger] emit(mapped, lc,
            ix_range_l(keys, nul, ix, ps, chunk_lo(j, size as int, nt as int, nl as int), chunk_lo(j + 1, size as int, nt as int, nl as int))) by {
            assert(ts[j].post(o0[j]));
        }
        assert forall|j: int| 0 <= j < nt implies rparts@[j]@.subrange(0, lens@[j] as int) == #[trigger]
            ix_range_r(keys, nul, ix, ps, chunk_lo(j, size as int, nt as int, nl as int), chunk_lo(j + 1, size as int, nt as int, nl as int)) by {
            assert(ts[j].post(o0[j]));
        }
        lemma_flat_ranges(lparts@, rparts@, lens@, keys, nul, ix, ps, mapped, lc, size as int, nt as int, nl as int, nt as int);
        assert(chunk_lo(nt as int, size as int, nt as int, nl as int) == nl);
    }
    let lens2 = copy_lens(&lens);
    let lt = CatTask { parts: lparts, lens, np: nt, dst: vec![0u32; sum], tmp: Vec::new() };
    let rt = CatTask { parts: rparts, lens: lens2, np: nt, dst: vec![0u32; sum], tmp: Vec::new() };
    proof {
        assert(lt.dst@.len() == sum);
        assert(rt.lens@ == lt.lens@);
        assert forall|j: int| 0 <= j < nt implies (#[trigger] lens@[j] as int) <= rparts@[j]@.len() by {
            assert(ts[j].post(o0[j]));
        }
        assert(lt.pre());
        assert(rt.pre());
    }
    let mut ctasks: Vec<CatTask> = Vec::new();
    ctasks.push(lt);
    ctasks.push(rt);
    let ghost cts = ctasks@;
    proof {
        assert(cts[0] == lt && cts[1] == rt);
        assert forall|i: int| 0 <= i < cts.len() implies #[trigger] cts[i].pre() by {
            if i == 0 { assert(cts[0].pre()); } else { assert(cts[1].pre()); }
        }
    }
    let mut cat = match fork_join(dispatch, ctasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    if cat.len() != 2 {
        return None;
    }
    let res_r = cat.remove(1);
    let res_l = cat.remove(0);
    proof {
        assert(cts[0].post(res_l));
        assert(cts[1].post(res_r));
    }
    Some((res_l, res_r))
}

proof fn lemma_flat_prefix(a: Seq<Vec<u32>>, la: Seq<usize>, b: Seq<Vec<u32>>, lb: Seq<usize>, k: int)
    requires
        0 <= k,
        k <= a.len(), k <= b.len(), k <= la.len(), k <= lb.len(),
        forall|q: int| 0 <= q < k ==> #[trigger] a[q] == b[q] && la[q] == lb[q],
    ensures
        flat(a, la, k) == flat(b, lb, k),
    decreases k,
{
    if k > 0 {
        lemma_flat_prefix(a, la, b, lb, k - 1);
        assert(a[k - 1] == b[k - 1] && la[k - 1] == lb[k - 1]);
    }
}

fn copy_lens(v: &Vec<usize>) -> (r: Vec<usize>)
    ensures r@ == v@,
{
    let mut r: Vec<usize> = Vec::new();
    let n = v.len();
    let mut i: usize = 0;
    while i < n
        invariant n == v@.len(), i <= n, r@ == v@.take(i as int),
        decreases n - i,
    {
        r.push(v[i]);
        proof {
            assert(v@.take(i + 1) =~= v@.take(i as int).push(v@[i as int]));
        }
        i = i + 1;
    }
    proof {
        assert(v@.take(n as int) =~= v@);
    }
    r
}

// ------------------------------------------------------------------------------------------- the ON condition

pub proof fn lemma_base_tuple<'a>(db: Database, rin: Seq<Input<'a>>, t: usize, id: u32)
    requires rin == seq![Input::<'a>::Base(t)],
    ensures
        tuple_row(db, rin, seq![id]) == slot_row(db, &rin[0], id),
{
    assert(tuple_row_k(db, rin, seq![id], 0) =~= Seq::<Val>::empty());
    assert(Seq::<Val>::empty() + slot_row(db, &rin[0], id) =~= slot_row(db, &rin[0], id));
}

proof fn lemma_single_base<'a, 'b>(db: Database, env: &Env<'a, 'b>, lin: Seq<Input<'a>>, t: usize, j: int, lrow: Row)
    requires
        env_ok(env, db),
        env.inputs@ == lin + seq![Input::<'a>::Base(t)],
        0 <= j < db.tables[t as int].len(),
        lrow.len() == prefix_width(lin, lin.len()),
    ensures ({
        let c = svals_view(env.ctx@);
        let wl = prefix_width(lin, lin.len());
        let st = crate::agent::relations::tuple_lists::single_tuple((lin.len() + 1) as nat, lin.len() as int, j as u32);
        &&& tuple_ok(db, env.inputs@, st)
        &&& env_agree(c + lrow + db.tables[t as int][j], env_row(db, env, st), skip_range(c.len(), c.len() + wl))
    }),
{
    let rin = seq![Input::<'a>::Base(t)];
    let c = svals_view(env.ctx@);
    let wl = prefix_width(lin, lin.len());
    let id = j as u32;
    let st = crate::agent::relations::tuple_lists::single_tuple((lin.len() + 1) as nat, lin.len() as int, id);
    let rt = seq![id];
    assert(env.inputs@[lin.len() as int] == Input::<'a>::Base(t));
    assert(input_wf(db, &env.inputs@[lin.len() as int]));
    assert(db.tables[t as int].len() < NULL_ID);
    assert(tuple_ok(db, rin, rt));
    let nt = null_tuple(lin.len());
    assert(st =~= nt + rt);
    lemma_null_tuple(db, lin);
    assert forall|k: int| 0 <= k < lin.len() implies input_wf(db, #[trigger] &lin[k]) by {
        assert(env.inputs@[k] == lin[k]);
    }
    lemma_tuple_concat(db, lin, rin, nt, rt);
    assert(tuple_ok(db, env.inputs@, st));
    lemma_base_tuple(db, rin, t, id);
    let rrow = db.tables[t as int][j];
    assert(tuple_row(db, rin, rt) == rrow);
    let x = c + lrow + rrow;
    let y = env_row(db, env, st);
    assert(y == c + (null_row(wl) + rrow));
    let rd = skip_range(c.len(), c.len() + wl);
    assert(null_row(wl).len() == wl);
    assert forall|i: int| 0 <= i < x.len() && col_read_ok(i as nat, rd) implies #[trigger] x[i] == y[i] by {
        if i < c.len() {
            assert(x[i] == c[i]);
            assert(y[i] == c[i]);
        } else {
            assert(i >= c.len() + wl);
            assert(x[i] == rrow[i - c.len() - wl]);
            assert(y[i] == rrow[i - c.len() - wl]);
        }
    }
}

/// The kernel filters' rows contain row `j` (no filter: every row).
pub open spec fn cur_has(cur: Option<Vec<u32>>, j: int) -> bool {
    cur matches Some(ids) ==> ids@.contains(j as u32)
}

pub open spec fn likes_pass(likes: Seq<LikeConj>, j: int) -> bool {
    forall|k: int| #![trigger likes[k]] 0 <= k < likes.len() ==> like_pass(likes[k].txt, likes[k].lp, likes[k].neg, j)
}

pub open spec fn likes_wf(likes: Seq<LikeConj>, n: nat) -> bool {
    forall|k: int| #![trigger likes[k]] 0 <= k < likes.len() ==> txt_wf(likes[k].txt, n) && like_pattern_wf(likes[k].lp)
}

proof fn lemma_likes_push(lk: Seq<LikeConj>, l: LikeConj, j: int)
    ensures likes_pass(lk.push(l), j) == (likes_pass(lk, j) && like_pass(l.txt, l.lp, l.neg, j)),
{
    let lk1 = lk.push(l);
    assert(lk1[lk.len() as int] == l);
    if likes_pass(lk, j) && like_pass(l.txt, l.lp, l.neg, j) {
        assert forall|k: int| #![trigger lk1[k]] 0 <= k < lk1.len() implies like_pass(lk1[k].txt, lk1[k].lp, lk1[k].neg, j) by {
            if k < lk.len() {
                assert(lk1[k] == lk[k]);
            }
        }
    }
    if likes_pass(lk1, j) {
        assert forall|k: int| #![trigger lk[k]] 0 <= k < lk.len() implies like_pass(lk[k].txt, lk[k].lp, lk[k].neg, j) by {
            assert(lk1[k] == lk[k]);
        }
    }
}

/// The pass flags of the table's rows: the kernel filters' rows AND every LIKE conjunct (`None`: a row outside the
/// LIKE fast path, or a worker failed).
pub fn pass_flags(cur: Option<Vec<u32>>, likes: Vec<LikeConj>, nr: usize, workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<(bool, Vec<Vec<u64>>)>)
    requires
        0 < nr < 0xffff_0000,
        cur matches Some(ids) ==> {
            &&& forall|i: int, k: int| 0 <= i < k < ids@.len() ==> ids@[i] < ids@[k]
            &&& forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < nr
        },
        likes_wf(likes@, nr as nat),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some((has, flags)) ==> flags_ok(has, flags@, Seq::new(nr as nat, |j: int| cur_has(cur, j) && likes_pass(likes@, j))),
{
    let ghost lk = likes@;
    let ghost cg = cur;
    let ghost base = Seq::new(nr as nat, |j: int| cur_has(cg, j));
    let mut has = cur.is_some();
    proof {
        assert(lk.take(0) =~= Seq::<LikeConj>::empty());
        assert forall|j: int| 0 <= j < nr implies likes_pass(lk.take(0), j) by {}
        assert(Seq::new(nr as nat, |j: int| base[j] && likes_pass(lk.take(0), j)) =~= base);
    }
    let mut flags: Vec<Vec<u64>> = match cur {
        Some(ids) => {
            let ghost idv = ids@;
            let f = flags_from_ids(ids, nr, workers, dispatch)?;
            proof {
                assert(Seq::new(nr as nat, |j: int| idv.contains(j as u32)) =~= base);
            }
            f
        },
        None => {
            proof {
                assert forall|r: int| 0 <= r < base.len() implies #[trigger] base[r] by {}
            }
            Vec::new()
        },
    };
    proof {
        assert(flags_ok(has, flags@, base));
        assert(flags_ok(has, flags@, Seq::new(nr as nat, |j: int| base[j] && likes_pass(lk.take(0), j))));
    }
    let mut likes = likes;
    let nk = likes.len();
    let mut k: usize = 0;
    while k < nk
        invariant
            0 < nr < 0xffff_0000,
            1 <= workers <= MAX_WORKERS,
            nk == lk.len(),
            k <= nk,
            likes@ == lk.subrange(k as int, nk as int),
            likes_wf(lk, nr as nat),
            base == Seq::new(nr as nat, |j: int| cur_has(cg, j)),
            flags_ok(has, flags@, Seq::new(nr as nat, |j: int| base[j] && likes_pass(lk.take(k as int), j))),
        decreases nk - k,
    {
        let ghost ps = Seq::new(nr as nat, |j: int| base[j] && likes_pass(lk.take(k as int), j));
        let l = likes.remove(0);
        proof {
            assert(l == lk[k as int]);
            assert(txt_wf(lk[k as int].txt, nr as nat) && like_pattern_wf(lk[k as int].lp));
            assert(likes@ =~= lk.subrange(k + 1, nk as int));
        }
        let ghost lg = l;
        let nf = like_flags(l, nr, has, flags, Ghost(ps), workers, dispatch)?;
        proof {
            assert(lk.take(k + 1) =~= lk.take(k as int).push(lg));
            assert forall|j: int| 0 <= j < nr implies (ps[j] && like_pass(lg.txt, lg.lp, lg.neg, j))
                == (base[j] && likes_pass(lk.take(k + 1), j)) by {
                lemma_likes_push(lk.take(k as int), lg, j);
            }
            assert(Seq::new(nr as nat, |j: int| ps[j] && like_pass(lg.txt, lg.lp, lg.neg, j))
                =~= Seq::new(nr as nat, |j: int| base[j] && likes_pass(lk.take(k + 1), j)));
        }
        flags = nf;
        has = true;
        k = k + 1;
    }
    proof {
        assert(lk.take(nk as int) =~= lk);
        assert(Seq::new(nr as nat, |j: int| base[j] && likes_pass(lk.take(nk as int), j))
            =~= Seq::new(nr as nat, |j: int| cur_has(cg, j) && likes_pass(lk, j)));
    }
    Some((has, flags))
}

/// The conjuncts of the ON condition split: key equalities `#x = #y` are kept in `rest`; every other conjunct must read
/// only the context and the right table: a LIKE conjunct on a text column of the table is kept in `likes` (matched
/// later by `right_row_pass_flags`), any other becomes a kernel filter of the table's rows (`None`: a conjunct of another kind, or
/// without a kernel). The result `cur` lists the rows passing every kernel filter (`None`: no kernel filter).
pub fn right_filter<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, ml: usize, wl: usize, x: usize, y: usize, t: usize,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(lin): Ghost<Seq<Input<'a>>>)
    -> (r: Option<(Option<Vec<u32>>, Vec<LikeConj>, Vec<&'a EPred>)>)
    requires
        env_ok(env, db),
        t < TABLE_COUNT,
        0 < db.tables[t as int].len(),
        env.inputs@ == lin + seq![Input::<'a>::Base(t)],
        ml == lin.len(),
        wl == prefix_width(lin, lin.len()),
        env.ctx@.len() + wl <= usize::MAX,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some((cur, likes, rest)) ==> {
            let c = svals_view(env.ctx@);
            &&& likes_wf(likes@, db.tables[t as int].len())
            &&& cur matches Some(ids) ==> {
                &&& forall|i: int, k: int| 0 <= i < k < ids@.len() ==> ids@[i] < ids@[k]
                &&& forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < db.tables[t as int].len()
            }
            &&& forall|q: int| 0 <= q < rest@.len() ==> key_eq_pred(view_pred(*#[trigger] rest@[q]), x as nat, y as nat)
            &&& forall|j: int, lrow: Row| 0 <= j < db.tables[t as int].len() && lrow.len() == wl ==>
                #[trigger] all_conj_true(db, c + lrow + db.tables[t as int][j], conj_views(conjs@))
                    == (cur_has(cur, j) && likes_pass(likes@, j)
                        && all_conj_true(db, c + lrow + db.tables[t as int][j], conj_views(rest@)))
        },
{
    let ghost c = svals_view(env.ctx@);
    let ghost rrows = db.tables[t as int];
    let ghost cv = conj_views(conjs@);
    let n = conjs.len();
    let nctx = env.ctx.len();
    let lo = nctx;
    let hi = nctx + wl;
    let ghost rd = skip_range(lo as nat, hi as nat);
    proof {
        assert(env.inputs@[ml as int] == Input::<'a>::Base(t));
        assert(input_wf(db, &env.inputs@[ml as int]));
    }
    let mut rest: Vec<&'a EPred> = Vec::new();
    let mut likes: Vec<LikeConj> = Vec::new();
    let mut cur: Option<Vec<u32>> = None;
    proof {
        assert(cv.take(0) =~= Seq::<Pred>::empty());
        assert(conj_views(rest@) =~= Seq::<Pred>::empty());
    }
    let mut q: usize = 0;
    while q < n
        invariant
            env_ok(env, db),
            t < TABLE_COUNT,
            0 < db.tables[t as int].len(),
            env.inputs@ == lin + seq![Input::<'a>::Base(t)],
            env.inputs@[ml as int] == Input::<'a>::Base(t),
            likes_wf(likes@, rrows.len()),
            ml == lin.len(),
            n == conjs@.len(),
            q <= n,
            1 <= workers <= MAX_WORKERS,
            c == svals_view(env.ctx@),
            lo == c.len(),
            hi == lo + wl,
            wl == prefix_width(lin, lin.len()),
            rd == skip_range(lo as nat, hi as nat),
            rrows == db.tables[t as int],
            cv == conj_views(conjs@),
            cur matches Some(ids) ==> {
                &&& forall|i: int, k: int| 0 <= i < k < ids@.len() ==> ids@[i] < ids@[k]
                &&& forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < rrows.len()
            },
            forall|w: int| 0 <= w < rest@.len() ==> key_eq_pred(view_pred(*#[trigger] rest@[w]), x as nat, y as nat),
            forall|j: int, lrow: Row| 0 <= j < rrows.len() && lrow.len() == wl ==>
                #[trigger] all_conj_true(db, c + lrow + rrows[j], cv.take(q as int))
                    == (cur_has(cur, j) && likes_pass(likes@, j) && all_conj_true(db, c + lrow + rrows[j], conj_views(rest@))),
        decreases n - q,
    {
        let p = conjs[q];
        let ghost rest0 = rest@;
        let ghost cur0 = cur;
        proof {
            assert(cv.take(q + 1) =~= cv.take(q as int).push(cv[q as int]));
            assert(cv[q as int] == view_pred(*p));
        }
        if is_key_eq(p, x, y) {
            rest.push(p);
            proof {
                assert(conj_views(rest@) =~= conj_views(rest0).push(view_pred(*p)));
                assert forall|j: int, lrow: Row| 0 <= j < rrows.len() && lrow.len() == wl implies
                    #[trigger] all_conj_true(db, c + lrow + rrows[j], cv.take(q + 1))
                        == (cur_has(cur, j) && likes_pass(likes@, j) && all_conj_true(db, c + lrow + rrows[j], conj_views(rest@))) by {
                    let e = c + lrow + rrows[j];
                    lemma_all_push(db, e, cv.take(q as int), cv[q as int]);
                    lemma_all_push(db, e, conj_views(rest0), view_pred(*p));
                }
                assert forall|w: int| 0 <= w < rest@.len() implies key_eq_pred(view_pred(*#[trigger] rest@[w]), x as nat, y as nat) by {
                    if w < rest0.len() {
                        assert(rest@[w] == rest0[w]);
                    }
                }
            }
        } else if let Some(l) = like_conj(env.ctx, env.tabs, p, wl, t, Ghost(db)) {
            let ghost lk0 = likes@;
            likes.push(l);
            proof {
                assert forall|j: int| #![trigger likes@[j]] 0 <= j < likes@.len() implies txt_wf(likes@[j].txt, rrows.len())
                    && like_pattern_wf(likes@[j].lp) by {
                    if j < lk0.len() {
                        assert(likes@[j] == lk0[j]);
                    }
                }
                assert forall|j: int, lrow: Row| 0 <= j < rrows.len() && lrow.len() == wl implies
                    #[trigger] all_conj_true(db, c + lrow + rrows[j], cv.take(q + 1))
                        == (cur_has(cur, j) && likes_pass(likes@, j) && all_conj_true(db, c + lrow + rrows[j], conj_views(rest@))) by {
                    let e = c + lrow + rrows[j];
                    lemma_all_push(db, e, cv.take(q as int), cv[q as int]);
                    lemma_likes_push(lk0, l, j);
                }
            }
        } else {
            if !crate::agent::planning::column_references::pred_avoids(p, lo, hi) {
                return None;
            }
            let r = match &cur {
                Some(ids) => crate::agent::filters::scan_kernels::kernel_filter(env, ml, p, Some(ids), workers, dispatch, Ghost(db)),
                None => crate::agent::filters::scan_kernels::kernel_filter(env, ml, p, None, workers, dispatch, Ghost(db)),
            };
            let nids = match r {
                Some(nids) => nids,
                None => { return None; },
            };
            proof {
                assert forall|j: int, lrow: Row| 0 <= j < rrows.len() && lrow.len() == wl implies
                    #[trigger] all_conj_true(db, c + lrow + rrows[j], cv.take(q + 1))
                        == (cur_has(Some(nids), j) && likes_pass(likes@, j) && all_conj_true(db, c + lrow + rrows[j], conj_views(rest@))) by {
                    let e = c + lrow + rrows[j];
                    let id = j as u32;
                    lemma_all_push(db, e, cv.take(q as int), cv[q as int]);
                    lemma_single_base(db, env, lin, t, j, lrow);
                    let st = crate::agent::relations::tuple_lists::single_tuple((lin.len() + 1) as nat, lin.len() as int, id);
                    assert(db_agree(db, db, rd));
                    crate::engine_link::locality::lemma_pred_local(db, db, e, env_row(db, env, st), view_pred(*p), rd);
                    assert((id as int) < input_len(db, &env.inputs@[ml as int]));
                    assert(env.inputs@.len() == lin.len() + 1);
                    match cur0 {
                        Some(ids) => {
                            if nids@.contains(id) {
                                assert(ids@.contains(id));
                            }
                        },
                        None => {},
                    }
                }
            }
            cur = Some(nids);
        }
        q = q + 1;
    }
    proof {
        assert(cv.take(n as int) =~= cv);
    }
    Some((cur, likes, rest))
}

pub proof fn lemma_ix_truth(db: Database, c: Row, lrows: Seq<Row>, rrows: Seq<Row>, onp: Pred, rest: Seq<Pred>, x: nat, y: nat,
    wl: nat, cr: int, keys: Seq<i64>, nul: Seq<bool>, ps: Seq<bool>)
    requires
        on_total(db, c, lrows, rrows, onp),
        has_key(onp, x, y),
        c.len() <= x < c.len() + wl,
        y == c.len() + wl + cr,
        0 <= cr,
        keys.len() == lrows.len(),
        nul.len() == lrows.len(),
        ps.len() == rrows.len(),
        forall|i: int| 0 <= i < lrows.len() ==> (#[trigger] lrows[i]).len() == wl,
        forall|i: int| 0 <= i < lrows.len() ==> if nul[i] { (c + #[trigger] lrows[i])[x as int] is Null }
            else { (c + lrows[i])[x as int] == Val::Int(keys[i] as int) },
        forall|j: int| 0 <= j < rrows.len() ==> cr < (#[trigger] rrows[j]).len() && rrows[j][cr] is Int,
        forall|q: int| 0 <= q < rest.len() ==> key_eq_pred(#[trigger] rest[q], x, y),
        forall|j: int, lrow: Row| 0 <= j < rrows.len() && lrow.len() == wl ==>
            #[trigger] all_conj_true(db, c + lrow + rrows[j], and_conjs(onp))
                == (ps[j] && all_conj_true(db, c + lrow + rrows[j], rest)),
    ensures
        forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() ==>
            (#[trigger] truth_matrix(db, c, lrows, rrows, onp)[i][j] is True)
                == (!nul[i] && rrows[j][cr] == Val::Int(keys[i] as int) && ps[j]),
{
    let tm = truth_matrix(db, c, lrows, rrows, onp);
    assert forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() implies
        (#[trigger] tm[i][j] is True) == (!nul[i] && rrows[j][cr] == Val::Int(keys[i] as int) && ps[j]) by {
        let e = c + lrows[i] + rrows[j];
        assert(eval_pred(db, e, onp) is Ok);
        assert(tm[i][j] == eval_pred(db, e, onp)->Ok_0);
        lemma_on_conjs(db, e, onp);
        assert(lrows[i].len() == wl);
        let u = (c + lrows[i])[x as int];
        let v = rrows[j][cr];
        assert(e[x as int] == u);
        assert(e[y as int] == v);
        if tm[i][j] is True {
            assert(eval_pred(db, e, onp) == Ok::<Truth, SqlError>(Truth::True));
            lemma_has_key(db, e, onp, x, y);
            if nul[i] {
                assert(u is Null);
                assert(!eq_true(u, v));
            }
            assert(!nul[i]);
            lemma_key_eq(u, v);
            assert(all_conj_true(db, e, and_conjs(onp)));
        }
        if !nul[i] && v == Val::Int(keys[i] as int) && ps[j] {
            assert forall|q: int| 0 <= q < rest.len() implies eval_pred(db, e, #[trigger] rest[q]) == Ok::<Truth, SqlError>(Truth::True) by {
                assert(key_eq_pred(rest[q], x, y));
                assert(eval_expr(db, e, Expr::Col(x)) == Ok::<Val, SqlError>(u));
                assert(eval_expr(db, e, Expr::Col(y)) == Ok::<Val, SqlError>(u));
                assert(compare(u, u) == Some(0int));
            }
            assert(all_conj_true(db, e, rest));
            assert(all_conj_true(db, e, and_conjs(onp)));
        }
    }
}

// ------------------------------------------------------------------------------------------- output

pub fn table_posmap<'a>(t: usize, w: usize, Ghost(db): Ghost<Database>) -> (pm: Vec<(usize, usize)>)
    requires
        t < TABLE_COUNT,
        w == table_width(t as int),
    ensures
        posmap_ok(pm@, seq![Input::<'a>::Base(t)]),
{
    let ghost rin = seq![Input::<'a>::Base(t)];
    let mut pm: Vec<(usize, usize)> = Vec::new();
    let mut c: usize = 0;
    while c < w
        invariant c <= w, pm@.len() == c, forall|q: int| 0 <= q < c ==> #[trigger] pm@[q] == (0usize, q as usize),
        decreases w - c,
    {
        pm.push((0, c));
        c = c + 1;
    }
    proof {
        assert(prefix_width(rin, 0) == 0);
        assert(prefix_width(rin, 1) == input_width(&rin[0]));
        assert(input_width(&rin[0]) == w);
        assert forall|q: int| 0 <= q < pm@.len() implies {
            let (k, cc) = #[trigger] pm@[q];
            &&& k < rin.len()
            &&& cc < input_width(&rin[k as int])
            &&& q == prefix_width(rin, k as nat) + cc
        } by {
            assert(pm@[q] == (0usize, q as usize));
        }
    }
    pm
}

fn gather_left(lrs: &RowSet, lidx: &Vec<u32>) -> (ids: Vec<Vec<u32>>)
    requires
        forall|k: int| 0 <= k < lrs.ids@.len() ==> (#[trigger] lrs.ids@[k])@.len() == lrs.n,
        forall|r: int| 0 <= r < lidx@.len() ==> (#[trigger] lidx@[r] as int) < lrs.n,
    ensures
        ids@.len() == lrs.ids@.len(),
        forall|k: int| 0 <= k < ids@.len() ==> (#[trigger] ids@[k])@.len() == lidx@.len(),
        forall|k: int, r: int| 0 <= k < ids@.len() && 0 <= r < lidx@.len() ==> (#[trigger] ids@[k]@[r]) == lrs.ids@[k]@[lidx@[r] as int],
{
    let n = lidx.len();
    let ml = lrs.ids.len();
    let mut ids: Vec<Vec<u32>> = Vec::new();
    let mut k: usize = 0;
    while k < ml
        invariant
            forall|kk: int| 0 <= kk < lrs.ids@.len() ==> (#[trigger] lrs.ids@[kk])@.len() == lrs.n,
            forall|r: int| 0 <= r < lidx@.len() ==> (#[trigger] lidx@[r] as int) < lrs.n,
            n == lidx@.len(),
            ml == lrs.ids@.len(),
            k <= ml,
            ids@.len() == k,
            forall|x: int| 0 <= x < k ==> (#[trigger] ids@[x])@.len() == n,
            forall|x: int, r: int| 0 <= x < k && 0 <= r < n ==> (#[trigger] ids@[x]@[r]) == lrs.ids@[x]@[lidx@[r] as int],
        decreases ml - k,
    {
        let mut col: Vec<u32> = Vec::with_capacity(n);
        let src = &lrs.ids[k];
        let mut r: usize = 0;
        while r < n
            invariant
                forall|kk: int| 0 <= kk < lrs.ids@.len() ==> (#[trigger] lrs.ids@[kk])@.len() == lrs.n,
                forall|rr: int| 0 <= rr < lidx@.len() ==> (#[trigger] lidx@[rr] as int) < lrs.n,
                n == lidx@.len(),
                k < ml,
                ml == lrs.ids@.len(),
                src@ == lrs.ids@[k as int]@,
                r <= n,
                col@.len() == r,
                forall|yy: int| 0 <= yy < r ==> #[trigger] col@[yy] == lrs.ids@[k as int]@[lidx@[yy] as int],
            decreases n - r,
        {
            let li = lidx[r] as usize;
            col.push(src[li]);
            r = r + 1;
        }
        let ghost before = ids@;
        ids.push(col);
        proof {
            assert forall|x: int, r: int| 0 <= x < k + 1 && 0 <= r < n implies (#[trigger] ids@[x]@[r]) == lrs.ids@[x]@[lidx@[r] as int] by {
                if x < k {
                    assert(ids@[x] == before[x]);
                }
            }
        }
        k = k + 1;
    }
    ids
}

/// Position `x` of the environment row of `lrow` is the key `k` (`n`: NULL).
pub open spec fn key_row_ok(c: Row, lrow: Row, x: nat, k: i64, n: bool) -> bool {
    if n { (c + lrow)[x as int] is Null } else { (c + lrow)[x as int] == Val::Int(k as int) }
}

/// An integer key column of the only (base) input of a tuple list.
pub enum KeyCol {
    C32(&'static [i32], usize),
    C64(&'static [i64], usize),
}

/// The integer column holding position `pos` of the rows of a tuple list over one base input, with its length
/// (`None`: another shape; the keys are then read per row).
pub fn key_column<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, pos: usize, Ghost(db): Ghost<Database>) -> (r: Option<KeyCol>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
    ensures
        r matches Some(kc) ==> env.inputs@.len() == 1 && rs.ids@.len() == 1 && match kc {
            KeyCol::C32(v, cl) => v@.len() == cl && forall|q: int| 0 <= q < rs.n ==>
                pos < (#[trigger] env_row(db, env, src_tuple(rs, q))).len()
                && (rs.ids@[0]@[q] == NULL_ID || (rs.ids@[0]@[q] as int) < cl)
                && (if rs.ids@[0]@[q] == NULL_ID { env_row(db, env, src_tuple(rs, q))[pos as int] is Null }
                    else { env_row(db, env, src_tuple(rs, q))[pos as int] == Val::Int(v@[rs.ids@[0]@[q] as int] as int) }),
            KeyCol::C64(v, cl) => v@.len() == cl && forall|q: int| 0 <= q < rs.n ==>
                pos < (#[trigger] env_row(db, env, src_tuple(rs, q))).len()
                && (rs.ids@[0]@[q] == NULL_ID || (rs.ids@[0]@[q] as int) < cl)
                && (if rs.ids@[0]@[q] == NULL_ID { env_row(db, env, src_tuple(rs, q))[pos as int] is Null }
                    else { env_row(db, env, src_tuple(rs, q))[pos as int] == Val::Int(v@[rs.ids@[0]@[q] as int] as int) }),
        },
{
    if env.inputs.len() != 1 || rs.ids.len() != 1 {
        return None;
    }
    let t = match &env.inputs[0] {
        Input::Base(t) => *t,
        Input::Mat(_) => { return None; },
    };
    let nctx = env.ctx.len();
    if pos < nctx || pos - nctx >= env.posmap.len() {
        return None;
    }
    let p = pos - nctx;
    let (k, c) = env.posmap[p];
    proof {
        assert(env.posmap@[p as int] == (k, c));
        assert(k < 1);
        assert(p == prefix_width(env.inputs@, k as nat) + c);
        assert(prefix_width(env.inputs@, 0) == 0);
        assert(p == c);
        assert(input_wf(db, &env.inputs@[0]));
        assert(table_ok(env.tabs, db, t as int));
        assert(c < table_width(t as int));
    }
    let rows = env.tabs.rows[t];
    if rows == 0 {
        return None;
    }
    proof {
        assert(tcol_wf(env.tabs.cols@[t as int][c as int], rows as int));
    }
    match &env.tabs.cols[t][c] {
        TCol::I32(v) => {
            let cl = v.len();
            proof {
                assert forall|q: int| 0 <= q < rs.n implies pos < (#[trigger] env_row(db, env, src_tuple(rs, q))).len()
                    && (rs.ids@[0]@[q] == NULL_ID || (rs.ids@[0]@[q] as int) < cl)
                    && (if rs.ids@[0]@[q] == NULL_ID { env_row(db, env, src_tuple(rs, q))[pos as int] is Null }
                        else { env_row(db, env, src_tuple(rs, q))[pos as int] == Val::Int(v@[rs.ids@[0]@[q] as int] as int) }) by {
                    lemma_base_key(db, env, rs, t, c, q);
                    let id = rs.ids@[0]@[q];
                    if id != NULL_ID {
                        assert(db.tables[t as int][id as int][c as int] == tcol_value(env.tabs.cols@[t as int][c as int], id as int));
                    }
                }
            }
            Some(KeyCol::C32(*v, cl))
        },
        TCol::I64(v) => {
            let cl = v.len();
            proof {
                assert forall|q: int| 0 <= q < rs.n implies pos < (#[trigger] env_row(db, env, src_tuple(rs, q))).len()
                    && (rs.ids@[0]@[q] == NULL_ID || (rs.ids@[0]@[q] as int) < cl)
                    && (if rs.ids@[0]@[q] == NULL_ID { env_row(db, env, src_tuple(rs, q))[pos as int] is Null }
                        else { env_row(db, env, src_tuple(rs, q))[pos as int] == Val::Int(v@[rs.ids@[0]@[q] as int] as int) }) by {
                    lemma_base_key(db, env, rs, t, c, q);
                    let id = rs.ids@[0]@[q];
                    if id != NULL_ID {
                        assert(db.tables[t as int][id as int][c as int] == tcol_value(env.tabs.cols@[t as int][c as int], id as int));
                    }
                }
            }
            Some(KeyCol::C64(*v, cl))
        },
        _ => None,
    }
}

// ------------------------------------------------------------------------------------------- the entry

/// The left keys as the probe receives them: `kc` (an integer column at the left ids of a one-input tuple list) or
/// `pre` (precomputed keys and NULL flags) gives key `keys[i]` (`nul[i]`: NULL) for tuple `i`.
pub open spec fn keys_given(lrs: RowSet, kc: Option<KeyCol>, pre: Option<(Vec<i64>, Vec<bool>)>, keys: Seq<i64>, nul: Seq<bool>) -> bool {
    &&& keys.len() == lrs.n
    &&& nul.len() == lrs.n
    &&& match kc {
        Some(KeyCol::C32(v, cl)) => lrs.ids@.len() == 1 && v@.len() == cl && forall|i: int| 0 <= i < lrs.n ==> {
            let id = #[trigger] lrs.ids@[0]@[i];
            &&& (id == NULL_ID || (id as int) < cl)
            &&& nul[i] == (id == NULL_ID)
            &&& keys[i] == if id == NULL_ID { 0i64 } else { v@[id as int] as i64 }
        },
        Some(KeyCol::C64(v, cl)) => lrs.ids@.len() == 1 && v@.len() == cl && forall|i: int| 0 <= i < lrs.n ==> {
            let id = #[trigger] lrs.ids@[0]@[i];
            &&& (id == NULL_ID || (id as int) < cl)
            &&& nul[i] == (id == NULL_ID)
            &&& keys[i] == if id == NULL_ID { 0i64 } else { v@[id as int] }
        },
        None => pre matches Some(p) && p.0@ == keys && p.1@ == nul,
    }
}

proof fn lemma_ix_out<'a>(db: Database, lin: Seq<Input<'a>>, t: usize, lrs: RowSet, out: RowSet, gl: Seq<u32>, gr: Seq<u32>)
    requires
        t < db.tables.len(),
        db.tables[t as int].len() < NULL_ID,
        rowset_wf(db, lin, &lrs),
        gl.len() == out.n,
        gr.len() == out.n,
        forall|q: int| 0 <= q < out.n ==> (#[trigger] gl[q] as int) < lrs.n,
        forall|q: int| 0 <= q < out.n ==> #[trigger] gr[q] == NULL_ID || (gr[q] as int) < db.tables[t as int].len(),
        out.ids@.len() == lin.len() + 1,
        forall|k: int| 0 <= k < out.ids@.len() ==> (#[trigger] out.ids@[k])@.len() == out.n,
        forall|q: int| 0 <= q < out.n ==> #[trigger] src_tuple(&out, q) == src_tuple(&lrs, gl[q] as int) + seq![gr[q]],
    ensures
        rowset_wf(db, lin + seq![Input::<'a>::Base(t)], &out),
        src_rows(db, lin + seq![Input::<'a>::Base(t)], &out)
            == pair_rows(src_rows(db, lin, &lrs), db.tables[t as int], table_width(t as int), gl, gr),
{
    let rin = seq![Input::<'a>::Base(t)];
    let lrows = src_rows(db, lin, &lrs);
    let rrows = db.tables[t as int];
    let w = table_width(t as int);
    assert(input_width(&rin[0]) == w);
    assert forall|q: int| 0 <= q < out.n implies tuple_ok(db, lin + rin, #[trigger] src_tuple(&out, q))
        && tuple_row(db, lin + rin, src_tuple(&out, q)) == pair_row(lrows, rrows, w, gl[q], gr[q]) by {
        let a = src_tuple(&lrs, gl[q] as int);
        let b = seq![gr[q]];
        assert(tuple_ok(db, lin, a));
        assert(tuple_ok(db, rin, b));
        lemma_tuple_concat(db, lin, rin, a, b);
        lemma_base_tuple(db, rin, t, gr[q]);
    }
    assert(src_rows(db, lin + rin, &out) =~= pair_rows(lrows, rrows, w, gl, gr));
}

/// The pairs of the probe as a tuple list over the left inputs and the table: in left order, every left tuple with
/// its matches (or NULL-padded), proved equal to the LEFT JOIN rows.
fn ix_join<'a>(lrs: RowSet, kc: Option<KeyCol>, pre: Option<(Vec<i64>, Vec<bool>)>, cur: Option<Vec<u32>>, likes: Vec<LikeConj>,
    kix: KIx, nr: usize,
    t: usize, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(lin): Ghost<Seq<Input<'a>>>,
    Ghost(c): Ghost<Row>, Ghost(onp): Ghost<Pred>, Ghost(rv): Ghost<Seq<Pred>>, Ghost(x): Ghost<nat>, Ghost(y): Ghost<nat>,
    Ghost(wl): Ghost<nat>, Ghost(cr): Ghost<int>, Ghost(keys0): Ghost<Seq<i64>>, Ghost(nul0): Ghost<Seq<bool>>) -> (r: Option<RowSet>)
    requires
        t < db.tables.len(),
        nr == db.tables[t as int].len(),
        0 < nr < NULL_ID,
        rowset_wf(db, lin, &lrs),
        lrs.n < NULL_ID,
        kix_ok(kix, db.tables[t as int], cr),
        0 <= cr,
        forall|j: int| 0 <= j < nr ==> cr < (#[trigger] db.tables[t as int][j]).len() && db.tables[t as int][j][cr] is Int,
        keys_given(lrs, kc, pre, keys0, nul0),
        forall|i: int| 0 <= i < lrs.n ==> #[trigger] key_row_ok(c, src_rows(db, lin, &lrs)[i], x, keys0[i], nul0[i]),
        cur matches Some(ids) ==> {
            &&& forall|i: int, k: int| 0 <= i < k < ids@.len() ==> ids@[i] < ids@[k]
            &&& forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < nr
        },
        on_total(db, c, src_rows(db, lin, &lrs), db.tables[t as int], onp),
        has_key(onp, x, y),
        c.len() <= x < c.len() + wl,
        y == c.len() + wl + cr,
        forall|i: int| 0 <= i < lrs.n ==> (#[trigger] src_rows(db, lin, &lrs)[i]).len() == wl,
        forall|q: int| 0 <= q < rv.len() ==> key_eq_pred(#[trigger] rv[q], x, y),
        likes_wf(likes@, nr as nat),
        nr < 0xffff_0000,
        forall|j: int, lrow: Row| 0 <= j < nr && lrow.len() == wl ==>
            #[trigger] all_conj_true(db, c + lrow + db.tables[t as int][j], and_conjs(onp))
                == (cur_has(cur, j) && likes_pass(likes@, j) && all_conj_true(db, c + lrow + db.tables[t as int][j], rv)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(out) ==> rowset_wf(db, lin + seq![Input::<'a>::Base(t)], &out)
            && src_rows(db, lin + seq![Input::<'a>::Base(t)], &out) == left_join_rows(src_rows(db, lin, &lrs), db.tables[t as int],
                truth_matrix(db, c, src_rows(db, lin, &lrs), db.tables[t as int], onp), table_width(t as int)),
{
    let ghost lrows = src_rows(db, lin, &lrs);
    let ghost rrows = db.tables[t as int];
    let ghost lg = lrs;
    let nl = lrs.n;
    let ghost ps: Seq<bool> = Seq::new(nr as nat, |j: int| cur_has(cur, j) && likes_pass(likes@, j));
    let (has, flags) = pass_flags(cur, likes, nr, workers, dispatch)?;
    proof {
        assert(flags_ok(has, flags@, ps));
        assert forall|i: int| 0 <= i < lrows.len() implies if nul0[i] { (c + #[trigger] lrows[i])[x as int] is Null }
            else { (c + lrows[i])[x as int] == Val::Int(keys0[i] as int) } by {
            assert(key_row_ok(c, lrows[i], x, keys0[i], nul0[i]));
        }
        assert forall|j: int, lrow: Row| 0 <= j < rrows.len() && lrow.len() == wl implies
            #[trigger] all_conj_true(db, c + lrow + rrows[j], and_conjs(onp)) == (ps[j] && all_conj_true(db, c + lrow + rrows[j], rv)) by {
        }
        lemma_ix_truth(db, c, lrows, rrows, onp, rv, x, y, wl, cr, keys0, nul0, ps);
    }
    // The left id column (emitted directly when the left side has one input) and the key source.
    let mapped = lrs.ids.len() == 1;
    let mut lids = lrs.ids;
    let lcol: Arc<Vec<u32>> = if mapped { Arc::new(lids.remove(0)) } else { Arc::new(Vec::new()) };
    let ghost lc = (*lcol)@;
    let lrs2 = RowSet { n: nl, ids: lids };
    proof {
        if mapped {
            assert(lc == lg.ids@[0]@);
        }
        assert forall|k: int| 0 <= k < lrs2.ids@.len() implies (#[trigger] lrs2.ids@[k]) == lg.ids@[k + if mapped { 1int } else { 0int }] by {}
    }
    let ks: KeySrc = match kc {
        Some(KeyCol::C32(col, cl)) => KeySrc::C32(col, cl, lcol.clone()),
        Some(KeyCol::C64(col, cl)) => KeySrc::C64(col, cl, lcol.clone()),
        None => match pre {
            Some((kv, kn)) => KeySrc::Pre(Arc::new(kv), Arc::new(kn)),
            None => { return None; },
        },
    };
    proof {
        match kc {
            Some(KeyCol::C32(col, cl)) => {
                assert(lc.len() == nl);
                assert forall|i: int| 0 <= i < lc.len() implies #[trigger] lc[i] == NULL_ID || (lc[i] as int) < cl by {
                    assert(lc[i] == lg.ids@[0]@[i]);
                }
            },
            Some(KeyCol::C64(col, cl)) => {
                assert(lc.len() == nl);
                assert forall|i: int| 0 <= i < lc.len() implies #[trigger] lc[i] == NULL_ID || (lc[i] as int) < cl by {
                    assert(lc[i] == lg.ids@[0]@[i]);
                }
            },
            None => {},
        }
        assert(ks_wf(ks));
        assert(ks_keys(ks) =~= keys0) by {
            match kc {
                Some(KeyCol::C32(col, cl)) => {
                    assert forall|i: int| 0 <= i < nl implies ks_keys(ks)[i] == keys0[i] by {
                        assert(lc[i] == lg.ids@[0]@[i]);
                    }
                },
                Some(KeyCol::C64(col, cl)) => {
                    assert forall|i: int| 0 <= i < nl implies ks_keys(ks)[i] == keys0[i] by {
                        assert(lc[i] == lg.ids@[0]@[i]);
                    }
                },
                None => {},
            }
        }
        assert(ks_nuls(ks) =~= nul0) by {
            match kc {
                Some(KeyCol::C32(col, cl)) => {
                    assert forall|i: int| 0 <= i < nl implies ks_nuls(ks)[i] == nul0[i] by {
                        assert(lc[i] == lg.ids@[0]@[i]);
                    }
                },
                Some(KeyCol::C64(col, cl)) => {
                    assert forall|i: int| 0 <= i < nl implies ks_nuls(ks)[i] == nul0[i] by {
                        assert(lc[i] == lg.ids@[0]@[i]);
                    }
                },
                None => {},
            }
        }
    }
    let (v0, v1) = ix_probe(ks, Ghost(keys0), Ghost(nul0), kix, Ghost(rrows), Ghost(cr), has, flags, Ghost(ps), lcol, mapped, workers,
        dispatch)?;
    let ghost gl = ix_range_l(keys0, nul0, kix, ps, 0, nl as int);
    let ghost gr = ix_range_r(keys0, nul0, kix, ps, 0, nl as int);
    let ghost w = table_width(t as int);
    proof {
        lemma_ix_range_ok(keys0, nul0, kix, rrows, cr, ps, 0, nl as int);
        if !mapped {
            lemma_emit_plain(lc, gl);
        }
    }
    let n = v1.len();
    let mut ids: Vec<Vec<u32>> = if mapped {
        let mut ids: Vec<Vec<u32>> = Vec::new();
        ids.push(v0);
        ids
    } else {
        gather_left(&lrs2, &v0)
    };
    ids.push(v1);
    let out = RowSet { n, ids };
    proof {
        assert forall|q: int| 0 <= q < out.n implies #[trigger] src_tuple(&out, q) == src_tuple(&lg, gl[q] as int) + seq![gr[q]] by {
            assert((gl[q] as int) < nl);
            if mapped {
                assert(src_tuple(&lg, gl[q] as int) =~= seq![lc[gl[q] as int]]);
                assert(out.ids@[0]@[q] == lc[gl[q] as int]);
            } else {
                assert forall|k: int| 0 <= k < lg.ids@.len() implies out.ids@[k]@[q] == lg.ids@[k]@[gl[q] as int] by {
                    assert(lrs2.ids@[k] == lg.ids@[k]);
                }
            }
            assert(src_tuple(&out, q) =~= src_tuple(&lg, gl[q] as int) + seq![gr[q]]);
        }
        lemma_ix_out(db, lin, t, lg, out, gl, gr);
        lemma_ix_range_join(lrows, rrows, w, keys0, nul0, kix, ps, cr, truth_matrix(db, c, lrows, rrows, onp), nl as int);
        assert(lrows.take(nl as int) =~= lrows);
        assert(truth_matrix(db, c, lrows, rrows, onp).take(nl as int) =~= truth_matrix(db, c, lrows, rrows, onp));
    }
    Some(out)
}

pub proof fn lemma_ix_total<'a, 'b>(db: Database, env: &Env<'a, 'b>, cls: Seq<VClass>, lin: Seq<Input<'a>>, t: usize, lrs: &RowSet, onp: Pred)
    requires
        env_ok(env, db),
        env.inputs@ == lin + seq![Input::<'a>::Base(t)],
        rowset_wf(db, lin, lrs),
        forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls),
        pred_total(schema_spec(), cls, onp),
    ensures
        on_total(db, svals_view(env.ctx@), src_rows(db, lin, lrs), db.tables[t as int], onp),
{
    let c = svals_view(env.ctx@);
    let rin = seq![Input::<'a>::Base(t)];
    let lrows = src_rows(db, lin, lrs);
    let rrows = db.tables[t as int];
    assert forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() implies
        #[trigger] eval_pred(db, c + lrows[i] + rrows[j], onp) is Ok by {
        let lt = src_tuple(lrs, i);
        let rt = seq![j as u32];
        assert(env.inputs@[lin.len() as int] == rin[0]);
        assert(input_wf(db, &env.inputs@[lin.len() as int]));
        assert(tuple_ok(db, lin, lt));
        assert(tuple_ok(db, rin, rt));
        lemma_tuple_concat(db, lin, rin, lt, rt);
        lemma_base_tuple(db, rin, t, j as u32);
        assert(row_in(env_row(db, env, lt + rt), cls));
        assert(env_row(db, env, lt + rt) =~= c + lrows[i] + rrows[j]);
        lemma_pred_total(db, c + lrows[i] + rrows[j], cls, onp);
    }
}

/// What the index path returns.
pub enum IxOut<'a> {
    /// The LEFT JOIN's source (`None`: a bound was reached after the left source was consumed).
    Done(Option<Src<'a>>),
    /// The path does not apply: the left source, unchanged.
    Back(Src<'a>),
}

/// The applicability checks of the index path: a base table `t` on the right whose column at the right position of a
/// key conjunct `#x = #y` is an integer column with a key index. Returns `(t, x, y, cr, kix)`.
pub fn ix_plan<'a>(ls: &Src<'a>, right: &'a EQuery, on: &'a EPred, ctx: &Vec<SVal<'a>>, tabs: &Tables, Ghost(db): Ghost<Database>)
    -> (r: Option<(usize, usize, usize, usize, KIx)>)
    requires
        tables_ok(tabs, db),
    ensures
        r matches Some((t, x, y, cr, kix)) ==> {
            &&& view_query(*right) == Query::Table(t as nat)
            &&& t < TABLE_COUNT
            &&& 0 < db.tables[t as int].len() < 0xffff_0000
            &&& ls.rs.n < NULL_ID
            &&& ctx@.len() <= x < ctx@.len() + ls.posmap@.len()
            &&& y == ctx@.len() + ls.posmap@.len() + cr
            &&& cr < table_width(t as int)
            &&& has_key(view_pred(*on), x as nat, y as nat)
            &&& kix_ok(kix, db.tables[t as int], cr as int)
            &&& ls.inputs@.len() + 1 < usize::MAX
            &&& ctx@.len() + ls.posmap@.len() + table_width(t as int) <= usize::MAX
            &&& forall|j: int| 0 <= j < db.tables[t as int].len() ==>
                cr < (#[trigger] db.tables[t as int][j]).len() && db.tables[t as int][j][cr as int] is Int
        },
{
    let t = match right {
        EQuery::Table(t) => *t,
        _ => { return None; },
    };
    if t >= TABLE_COUNT {
        return None;
    }
    proof {
        assert(table_ok(tabs, db, t as int));
    }
    let nr = tabs.rows[t];
    let wr = tabs.ncols[t];
    let nl = ls.rs.n;
    let nctx = ctx.len();
    let wl = ls.posmap.len();
    let ml = ls.inputs.len();
    if nr == 0 || nr >= 0xffff_0000 || nl >= NULL_ID as usize || nctx > usize::MAX - wl || nctx + wl > usize::MAX - wr
        || ml >= usize::MAX - 1 {
        return None;
    }
    let (x, y) = find_key(on, nctx, nctx + wl, nctx + wl + wr)?;
    let cr = y - nctx - wl;
    let kix = tabs.ix[t][cr]?;
    let int_col = match &tabs.cols[t][cr] {
        TCol::I32(_) => true,
        TCol::I64(_) => true,
        _ => false,
    };
    if !int_col {
        return None;
    }
    proof {
        assert(kix_ok(kix, db.tables[t as int], cr as int));
        assert forall|j: int| 0 <= j < db.tables[t as int].len() implies
            cr < (#[trigger] db.tables[t as int][j]).len() && db.tables[t as int][j][cr as int] is Int by {
            lemma_table_row(db, t as int, j);
            assert(db.tables[t as int][j][cr as int] == tcol_value(tabs.cols@[t as int][cr as int], j));
        }
    }
    Some((t, x, y, cr, kix))
}

/// `left LEFT JOIN right ON on` through the key index of a base-table right side (see the module header); the left
/// source `ls` is evaluated already.
#[verifier::spinoff_prover]
pub fn index_left_join<'a>(ls: Src<'a>, left: &'a EQuery, right: &'a EQuery, on: &'a EPred, ctx: &Vec<SVal<'a>>, tabs: &Tables,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: IxOut<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        src_ok(db, tabs, ctx@, &ls, view_query(*left)),
        ls.posmap@.len() == query_arity(db.schema, view_query(*left)),
    ensures
        match r {
            IxOut::Done(Some(s)) => src_ok(db, tabs, ctx@, &s,
                    Query::LeftJoin { left: Box::new(view_query(*left)), right: Box::new(view_query(*right)), on: view_pred(*on) })
                && s.posmap@.len() == query_arity(db.schema, view_query(*left)) + query_arity(db.schema, view_query(*right)),
            IxOut::Done(None) => true,
            IxOut::Back(b) => src_ok(db, tabs, ctx@, &b, view_query(*left)) && b.posmap@.len() == ls.posmap@.len(),
        },
{
    let (t, x, y, cr, kix) = match ix_plan(&ls, right, on, ctx, tabs, Ghost(db)) {
        Some(p) => p,
        None => { return IxOut::Back(ls); },
    };
    let nr = tabs.rows[t];
    let wr = tabs.ncols[t];
    let nl = ls.rs.n;
    let wl = ls.posmap.len();
    let ml = ls.inputs.len();
    let ghost c = svals_view(ctx@);
    let ghost lin = ls.inputs@;
    let ghost rin = seq![Input::<'a>::Base(t)];
    let ghost lrows = src_rows(db, lin, &ls.rs);
    let ghost rrows = db.tables[t as int];
    let ghost onp = view_pred(*on);
    proof {
        assert(table_ok(tabs, db, t as int));
        lemma_rows_width(db, ls.inputs@, &ls.rs, ls.posmap@);
    }
    // The left keys: read by the tasks from an integer column of a single base input, else precomputed here.
    let lenv = Env { ctx, tabs, inputs: &ls.inputs, posmap: &ls.posmap };
    let kc = key_column(&lenv, &ls.rs, x, Ghost(db));
    let pre: Option<(Vec<i64>, Vec<bool>)> = if kc.is_some() {
        None
    } else {
        match int_keys(&lenv, &ls.rs, x, Ghost(db)) {
            Some(p) => Some(p),
            None => { return IxOut::Back(ls); },
        }
    };
    let ghost ids0 = ls.rs.ids@[0]@;
    let ghost keys0: Seq<i64> = match kc {
        Some(KeyCol::C32(v, cl)) => Seq::new(nl as nat, |i: int| if ids0[i] == NULL_ID { 0i64 } else { v@[ids0[i] as int] as i64 }),
        Some(KeyCol::C64(v, cl)) => Seq::new(nl as nat, |i: int| if ids0[i] == NULL_ID { 0i64 } else { v@[ids0[i] as int] }),
        None => pre->Some_0.0@,
    };
    let ghost nul0: Seq<bool> = match kc {
        Some(_) => Seq::new(nl as nat, |i: int| ids0[i] == NULL_ID),
        None => pre->Some_0.1@,
    };
    proof {
        assert forall|i: int| 0 <= i < lrows.len() implies #[trigger] key_row_ok(c, lrows[i], x as nat, keys0[i], nul0[i]) by {
            assert(env_row(db, &lenv, src_tuple(&ls.rs, i)) == c + lrows[i]);
            assert(x < env_row(db, &lenv, src_tuple(&ls.rs, i)).len());
        }
        match kc {
            Some(KeyCol::C32(v, cl)) => {
                assert forall|i: int| 0 <= i < ls.rs.n implies {
                    let id = #[trigger] ls.rs.ids@[0]@[i];
                    &&& (id == NULL_ID || (id as int) < cl)
                    &&& nul0[i] == (id == NULL_ID)
                    &&& keys0[i] == if id == NULL_ID { 0i64 } else { v@[id as int] as i64 }
                } by {
                    assert(x < env_row(db, &lenv, src_tuple(&ls.rs, i)).len());
                }
            },
            Some(KeyCol::C64(v, cl)) => {
                assert forall|i: int| 0 <= i < ls.rs.n implies {
                    let id = #[trigger] ls.rs.ids@[0]@[i];
                    &&& (id == NULL_ID || (id as int) < cl)
                    &&& nul0[i] == (id == NULL_ID)
                    &&& keys0[i] == if id == NULL_ID { 0i64 } else { v@[id as int] }
                } by {
                    assert(x < env_row(db, &lenv, src_tuple(&ls.rs, i)).len());
                }
            },
            None => {},
        }
        assert(keys_given(ls.rs, kc, pre, keys0, nul0));
    }
    let Src { inputs: linputs, posmap: lpm, rs: lrs } = ls;
    let mut inputs = linputs;
    inputs.push(Input::Base(t));
    let rpm = table_posmap(t, wr, Ghost(db));
    let pm = concat_posmap(&lpm, &rpm, ml, Ghost(lin), Ghost(rin));
    proof {
        assert(inputs@ =~= lin + rin);
        assert forall|k: int| 0 <= k < inputs@.len() implies input_wf(db, #[trigger] &inputs@[k]) by {
            if k < lin.len() {
                assert(inputs@[k] == lin[k]);
            } else {
                assert(inputs@[k] == rin[0]);
            }
        }
    }
    let env = Env { ctx, tabs, inputs: &inputs, posmap: &pm };
    // Totality of the ON condition, and the right-only filters.
    let cls = tuple_classes(&env, Ghost(db));
    let total = match &cls {
        Some(cl) => pred_total_exec(&schema_exec(), cl, on),
        None => false,
    };
    let mut conjs: Vec<&'a EPred> = Vec::new();
    crate::agent::relations::from_block_shape::collect_conjs(on, &mut conjs);
    proof {
        assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
        assert(conj_views(conjs@) =~= and_conjs(onp));
    }
    let filt = if total {
        right_filter(&env, &conjs, ml, wl, x, y, t, workers, dispatch, Ghost(db), Ghost(lin))
    } else {
        None
    };
    let (cur, likes, rest) = match filt {
        Some(p) => p,
        None => {
            inputs.pop();
            proof {
                assert(inputs@ =~= lin);
            }
            return IxOut::Back(Src { inputs, posmap: lpm, rs: lrs });
        },
    };
    // From here on the left source is consumed: a failure answers `Done(None)`.
    let ghost rv = conj_views(rest@);
    proof {
        let cl = cls->Some_0;
        lemma_ix_total(db, &env, cl@, lin, t, &lrs, onp);
        assert forall|q: int| 0 <= q < rv.len() implies key_eq_pred(#[trigger] rv[q], x as nat, y as nat) by {
            assert(rv[q] == view_pred(*rest@[q]));
        }
    }
    let out = match ix_join(lrs, kc, pre, cur, likes, kix, nr, t, workers, dispatch, Ghost(db), Ghost(lin), Ghost(c), Ghost(onp), Ghost(rv),
        Ghost(x as nat), Ghost(y as nat), Ghost(wl as nat), Ghost(cr as int), Ghost(keys0), Ghost(nul0)) {
        Some(o) => o,
        None => { return IxOut::Done(None); },
    };
    proof {
        assert(bag_ok(db, c, Query::Table(t as nat), rrows));
        lemma_left_join_link(db, c, view_query(*left), Query::Table(t as nat), onp, lrows, rrows, src_rows(db, lin + rin, &out));
        lemma_prefix_right(lin, rin, 1);
        assert(inputs@ == lin + rin);
        assert(tables_ok(tabs, db));
        assert(inputs_wf(db, inputs@));
        assert(posmap_ok(pm@, inputs@));
        assert(rowset_wf(db, inputs@, &out));
        assert(view_query(*right) == Query::Table(t as nat));
        assert(bag_ok(db, c, Query::LeftJoin { left: Box::new(view_query(*left)), right: Box::new(view_query(*right)), on: onp },
            src_rows(db, inputs@, &out)));
        assert(prefix_width(rin, 1) == table_width(t as int)) by {
            reveal_with_fuel(prefix_width, 2);
            assert(rin[0] == Input::<'a>::Base(t));
        }
        assert(pm@.len() == prefix_width(lin + rin, (lin + rin).len()));
        assert((lin + rin).len() == lin.len() + 1);
        assert(lpm@.len() == prefix_width(lin, lin.len()));
        assert(db.schema == schema_spec());
        assert(t < db.schema.len());
        assert(query_arity(db.schema, Query::Table(t as nat)) == table_width(t as int));
        assert(pm@.len() == query_arity(db.schema, view_query(*left)) + query_arity(db.schema, view_query(*right)));
    }
    IxOut::Done(Some(Src { inputs, posmap: pm, rs: out }))
}

} // verus!
