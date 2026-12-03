//! The groups of `partitioned_hash_group_by` (GROUP BY with a COUNT(DISTINCT) beside other aggregates) for a top-k caller: every group's
//! aggregate values, its key row left on its representative tuple of the list.
//!
//! Under `ORDER BY .. LIMIT` over millions of groups only a few rows are output; building every group's key columns
//! (one decoded value per key and group, on the calling thread) is wasted work. `hash_group_by_driver::hgroup_top` keeps per
//! group its representative tuple `pos[o]` (a position of the tuple list, moved into `ids`) and its aggregate
//! values; a key value is read from the representative's row of the key column (`htop_val`) only for the groups a
//! caller asks for. Meaning: row `o` of the groups is the key row of its representative (`hkrow`) followed by its
//! aggregate values (`htop_row`), as `hash_group_by_driver::hg_rel` builds it.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::aggregation::hash::stored_key_hashing::*;
use crate::agent::aggregation::hash::partitioned_hash_group_by::{HPlan, hplan_wf, tgood};
use crate::agent::aggregation::hash::hash_group_by_driver::arow;
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok};

verus! {

/// The groups: the plan, the tuple list (`n` tuples), per group its representative tuple and its aggregate values
/// (`acols[j][o]`: aggregate `j` of group `o`).
pub struct HTop {
    pub pl: Arc<HPlan>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub n: usize,
    pub pos: Vec<usize>,
    pub acols: Vec<Vec<SVal<'static>>>,
}

pub open spec fn htop_row(h: &HTop, o: int) -> Row {
    hkrow(h.pl.keys@, ids_tuple((*h.ids)@, h.pos@[o] as int)) + arow(h.acols@, h.pl.na as int, o)
}

pub open spec fn htop_rows(h: &HTop) -> Seq<Row> {
    Seq::new(h.pos@.len(), |o: int| htop_row(h, o))
}

pub open spec fn htop_ok(h: &HTop, nk: int, na: int) -> bool {
    &&& hplan_wf(*h.pl)
    &&& h.pl.keys@.len() == nk
    &&& h.pl.na == na
    &&& ids_len_ok((*h.ids)@, h.n as int)
    &&& h.pos@.len() < 0x4000_0000
    &&& forall|o: int| 0 <= o < h.pos@.len() ==> (#[trigger] h.pos@[o] as int) < h.n
            && tgood(*h.pl, ids_tuple((*h.ids)@, h.pos@[o] as int))
    &&& h.acols@.len() == na
    &&& forall|j: int| 0 <= j < na ==> (#[trigger] h.acols@[j])@.len() == h.pos@.len()
    &&& forall|j: int, o: int| 0 <= j < na && 0 <= o < h.pos@.len() ==> sval_ok(#[trigger] h.acols@[j]@[o])
}

pub proof fn lemma_htop_width(h: &HTop, nk: int, na: int, o: int)
    requires htop_ok(h, nk, na), 0 <= o < h.pos@.len(),
    ensures htop_row(h, o).len() == nk + na,
{
}

/// Column `c` of group `o`'s row: a key read from the representative's row of its column, or an aggregate value
/// (`None`: a key value outside the representation).
pub fn htop_val(h: &HTop, c: usize, o: usize, Ghost(nk): Ghost<int>, Ghost(na): Ghost<int>) -> (r: Option<SVal<'static>>)
    requires
        htop_ok(h, nk, na),
        c < nk + na,
        o < h.pos@.len(),
    ensures
        r matches Some(v) ==> v@ == htop_row(h, o as int)[c as int] && sval_ok(v),
{
    let pl: &HPlan = &*h.pl;
    let nkx = pl.keys.len();
    let q = h.pos[o];
    let ghost iv = (*h.ids)@;
    let ghost t = ids_tuple(iv, q as int);
    let ghost row = htop_row(h, o as int);
    proof {
        assert(row == hkrow(pl.keys@, t) + arow(h.acols@, pl.na as int, o as int));
        assert(hkrow(pl.keys@, t).len() == nkx);
    }
    if c < nkx {
        let hk = &pl.keys[c];
        let ids: &Vec<Vec<u32>> = &*h.ids;
        proof {
            reveal(tgood);
            reveal(hkeys_wf);
            assert(tgood(*pl, t));
            assert(hkeys_in(pl.keys@, t));
            assert(hk.k < t.len());
            assert(t.len() == iv.len());
            assert(hkey_wf(pl.keys@[c as int]));
            assert(iv[hk.k as int]@.len() == h.n);
            assert(t[hk.k as int] == iv[hk.k as int]@[q as int]);
        }
        let idl: &Vec<u32> = &ids[hk.k];
        let rr = idl[q] as usize;
        let (w0, w1) = match kenc_exec(&hk.col, rr, hk.len) {
            Some(w) => w,
            None => { return None; },
        };
        let v = kdec(&hk.col, w0, w1, Ghost(rr as int), Ghost(hk.len as int));
        proof {
            assert(row[c as int] == hkrow(pl.keys@, t)[c as int]);
            assert(hkrow(pl.keys@, t)[c as int] == hval(pl.keys@[c as int], t));
        }
        v
    } else {
        let j = c - nkx;
        let a = &h.acols[j];
        proof {
            assert(a@.len() == h.pos@.len());
            assert(row[c as int] == arow(h.acols@, pl.na as int, o as int)[j as int]);
        }
        Some(a[o])
    }
}

/// Column `c` of the rows at the entries `sel` (`None`: a key value outside the representation).
pub fn htop_col(h: &HTop, c: usize, sel: &Vec<usize>, Ghost(nk): Ghost<int>, Ghost(na): Ghost<int>)
    -> (r: Option<Vec<SVal<'static>>>)
    requires
        htop_ok(h, nk, na),
        c < nk + na,
        forall|t: int| 0 <= t < sel@.len() ==> (#[trigger] sel@[t] as int) < h.pos@.len(),
    ensures
        r matches Some(col) ==> col@.len() == sel@.len()
            && forall|t: int| 0 <= t < sel@.len() ==> (#[trigger] col@[t])@ == htop_row(h, sel@[t] as int)[c as int]
                && sval_ok(col@[t]),
{
    let m = sel.len();
    let mut col: Vec<SVal<'static>> = Vec::with_capacity(m);
    let mut t: usize = 0;
    while t < m
        invariant
            htop_ok(h, nk, na),
            c < nk + na,
            m == sel@.len(),
            forall|t2: int| 0 <= t2 < sel@.len() ==> (#[trigger] sel@[t2] as int) < h.pos@.len(),
            t <= m,
            col@.len() == t,
            forall|t2: int| 0 <= t2 < t ==> (#[trigger] col@[t2])@ == htop_row(h, sel@[t2] as int)[c as int]
                && sval_ok(col@[t2]),
        decreases m - t,
    {
        let o = sel[t];
        let v = match htop_val(h, c, o, Ghost(nk), Ghost(na)) {
            Some(v) => v,
            None => { return None; },
        };
        col.push(v);
        t = t + 1;
    }
    Some(col)
}

} // verus!
