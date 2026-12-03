//! The first `TOPK` groups by `numwait DESC, s_name` (the statement's ORDER BY on the group rows `grow`).
//!
//! A selection is a sorted list of at most `TOPK` group indices (`tsel` over the groups seen so far): `sel` holds
//! `min(seen, TOPK)` distinct seen indices sorted by the ORDER BY comparison of their rows (`ccmp`); while at most
//! `TOPK` were seen every one is selected; and every selected group sorts no later than every seen unselected one.
//! A group is offered (`offer`): one comparison with the last of a full list rejects most; otherwise its place is
//! found by bisection and, when the list was full, the last one leaves. Many groups are split into ranges selected in
//! parallel tasks (`top_range`, `TopTask`); one more selection over the ranges' selections is the selection over all
//! groups (`lemma_top_merge`). (The comparison is `keys_cmp` on the rows, a total preorder by `bridge::order`.)
use vstd::prelude::*;
use vstd::set_lib::lemma_len_subset;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::spec::value::*;
use crate::spec::order::*;
use crate::spec::ast::OrderKey;
use crate::spec::text::lex_cmp;
use crate::spec::scalar::compare;
use crate::spec::numeric::sign;
use crate::gendb_entry::stores::StoresView;
use crate::link::query::text_at;
use crate::bridge::order::{keys_ok, key_ok, lemma_keys_cmp_antisym, lemma_keys_cmp_trans, lemma_lex_cmp_antisym};
use crate::agent::cols::*;
use crate::agent::scan::SupMap;
use crate::agent::denot::q_order_keys;
use crate::agent::groups::*;
use crate::agent::common::words::range_cmp;
use crate::agent::hashed::{split, bnd_ok};

verus! {

/// Rows the statement returns at most (`LIMIT 100`).
pub const TOPK: usize = 100;

/// The output row of group `g`: `s_name, numwait`.
pub open spec fn grow(sv: StoresView, m: SupMap, grep: Seq<usize>, gt: Seq<u64>, g: int) -> Row {
    seq![Val::Text(gname(sv, m, grep[g] as int)), Val::Int(gt[g] as int)]
}

/// The output rows of all groups.
pub open spec fn grows(sv: StoresView, m: SupMap, grep: Seq<usize>, gt: Seq<u64>) -> Seq<Row> {
    Seq::new(grep.len(), |g: int| grow(sv, m, grep, gt, g))
}

/// ORDER BY key families: `numwait` an integer (1), `s_name` a text (3).
pub open spec fn ofams() -> Seq<int> { seq![1int, 3int] }

/// A row `(text, int)` has the ORDER BY key families.
pub proof fn lemma_row_keys_ok(n: Seq<u8>, t: int)
    ensures keys_ok(q_order_keys(), ofams(), seq![Val::Text(n), Val::Int(t)]),
{
    let keys = q_order_keys();
    let r = seq![Val::Text(n), Val::Int(t)];
    assert(key_ok(keys[0], ofams()[0], r));
    assert(key_ok(keys[1], ofams()[1], r));
}

/// The ORDER BY comparison of two rows `(text, int)`: count descending, then name.
pub proof fn lemma_row_cmp(n1: Seq<u8>, t1: int, n2: Seq<u8>, t2: int)
    ensures keys_cmp(q_order_keys(), seq![Val::Text(n1), Val::Int(t1)], seq![Val::Text(n2), Val::Int(t2)])
        == if t1 > t2 { -1 } else if t1 < t2 { 1 } else { lex_cmp(n1, n2) },
{
    let keys = q_order_keys();
    let (r1, r2) = (seq![Val::Text(n1), Val::Int(t1)], seq![Val::Text(n2), Val::Int(t2)]);
    assert(compare(r1[1], r2[1]) == Some(sign(t1 - t2)));
    assert(key_cmp(keys[0], r1, r2) == -sign(t1 - t2));
    assert(key_cmp(keys[1], r1, r2) == lex_cmp(n1, n2));
    let k1 = keys.drop_first();
    assert(k1 =~= seq![keys[1]]);
    assert(k1.drop_first() =~= Seq::<OrderKey>::empty());
    assert(keys_cmp(k1.drop_first(), r1, r2) == 0);
    assert(keys_cmp(k1, r1, r2) == lex_cmp(n1, n2));
}

/// The ORDER BY comparison of rows `a` and `b` (opaque: its laws are `lemma_ccmp`).
#[verifier::opaque]
pub open spec fn ccmp(rows: Seq<Row>, a: int, b: int) -> int { keys_cmp(q_order_keys(), rows[a], rows[b]) }

/// Every row has the ORDER BY key families.
pub open spec fn rows_ok(rows: Seq<Row>) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> keys_ok(q_order_keys(), ofams(), #[trigger] rows[i])
}

/// `ccmp` is antisymmetric and transitive.
pub proof fn lemma_ccmp(rows: Seq<Row>, x: int, y: int, z: int)
    requires rows_ok(rows), 0 <= x < rows.len(), 0 <= y < rows.len(), 0 <= z < rows.len(),
    ensures
        ccmp(rows, x, y) == -ccmp(rows, y, x),
        ccmp(rows, x, y) <= 0 && ccmp(rows, y, z) <= 0 ==> ccmp(rows, x, z) <= 0,
        ccmp(rows, x, y) < 0 && ccmp(rows, y, z) <= 0 ==> ccmp(rows, x, z) < 0,
        ccmp(rows, x, y) <= 0 && ccmp(rows, y, z) < 0 ==> ccmp(rows, x, z) < 0,
{
    reveal(ccmp);
    let (k, f) = (q_order_keys(), ofams());
    lemma_keys_cmp_antisym(k, f, rows[x], rows[y]);
    lemma_keys_cmp_antisym(k, f, rows[y], rows[z]);
    lemma_keys_cmp_antisym(k, f, rows[x], rows[z]);
    if ccmp(rows, x, y) <= 0 && ccmp(rows, y, z) <= 0 {
        lemma_keys_cmp_trans(k, f, rows[x], rows[y], rows[z]);
    }
    if ccmp(rows, x, y) < 0 && ccmp(rows, y, z) <= 0 && ccmp(rows, x, z) >= 0 {
        // then z <= x, and y <= z <= x contradicts x < y
        lemma_keys_cmp_trans(k, f, rows[y], rows[z], rows[x]);
    }
    if ccmp(rows, x, y) <= 0 && ccmp(rows, y, z) < 0 && ccmp(rows, x, z) >= 0 {
        // then z <= x <= y contradicts y < z
        lemma_keys_cmp_trans(k, f, rows[z], rows[x], rows[y]);
    }
}

/// The selection invariant after rows `0..i` (see the module header).
pub open spec fn top_inv(rows: Seq<Row>, i: int, sel: Seq<usize>) -> bool {
    &&& 0 <= i <= rows.len() <= usize::MAX
    &&& rows_ok(rows)
    &&& sel.len() == if i <= TOPK { i } else { TOPK as int }
    &&& sel.no_duplicates()
    &&& forall|t: int| 0 <= t < sel.len() ==> (#[trigger] sel[t] as int) < i
    &&& forall|a: int, b: int| 0 <= a < b < sel.len() ==> ccmp(rows, sel[a] as int, sel[b] as int) <= 0
    &&& i <= TOPK ==> forall|x: int| 0 <= x < i ==> #[trigger] sel.contains(x as usize)
    &&& forall|x: int, a: int| 0 <= x < i && !sel.contains(x as usize) && 0 <= a < sel.len()
            ==> #[trigger] ccmp(rows, sel[a] as int, x) <= 0
}

/// The selection invariant over the seen groups `sn` (`cnt` of them): `sel` holds `min(cnt, TOPK)` distinct seen
/// indices, sorted by `ccmp`; while at most `TOPK` were seen every seen index is selected; and every selected group
/// sorts no later than every seen unselected one. `top_inv` is this invariant over the groups `0..i`.
pub open spec fn tsel(rows: Seq<Row>, sn: spec_fn(int) -> bool, cnt: int, sel: Seq<usize>) -> bool {
    &&& rows.len() <= usize::MAX
    &&& rows_ok(rows)
    &&& 0 <= cnt
    &&& sel.len() == if cnt <= TOPK { cnt } else { TOPK as int }
    &&& sel.no_duplicates()
    &&& forall|t: int| 0 <= t < sel.len() ==> (#[trigger] sel[t] as int) < rows.len() && sn(sel[t] as int)
    &&& forall|a: int, b: int| 0 <= a < b < sel.len() ==> ccmp(rows, sel[a] as int, sel[b] as int) <= 0
    &&& cnt <= TOPK ==> forall|x: int| 0 <= x < rows.len() && #[trigger] sn(x) ==> sel.contains(x as usize)
    &&& forall|x: int, a: int| 0 <= x < rows.len() && sn(x) && !sel.contains(x as usize) && 0 <= a < sel.len()
            ==> #[trigger] ccmp(rows, sel[a] as int, x) <= 0
}

/// The invariant depends on the seen groups only through which they are.
pub proof fn lemma_tsel_ext(rows: Seq<Row>, sn1: spec_fn(int) -> bool, sn2: spec_fn(int) -> bool, cnt: int, sel: Seq<usize>)
    requires tsel(rows, sn1, cnt, sel), forall|y: int| #[trigger] sn1(y) == sn2(y),
    ensures tsel(rows, sn2, cnt, sel),
{
    assert forall|t: int| 0 <= t < sel.len() implies (#[trigger] sel[t] as int) < rows.len() && sn2(sel[t] as int) by {
        assert(sn1(sel[t] as int));
    }
    if cnt <= TOPK {
        assert forall|x: int| 0 <= x < rows.len() && #[trigger] sn2(x) implies sel.contains(x as usize) by {
            assert(sn1(x));
        }
    }
    assert forall|x: int, a: int| 0 <= x < rows.len() && sn2(x) && !sel.contains(x as usize) && 0 <= a < sel.len()
        implies #[trigger] ccmp(rows, sel[a] as int, x) <= 0 by {
        assert(sn1(x));
    }
}

/// Nothing seen: the empty list.
pub proof fn lemma_tsel_empty(rows: Seq<Row>, sn: spec_fn(int) -> bool)
    requires rows.len() <= usize::MAX, rows_ok(rows), forall|y: int| !#[trigger] sn(y),
    ensures tsel(rows, sn, 0, Seq::<usize>::empty()),
{
}

/// The groups `0..i` seen: `tsel` is `top_inv`.
pub proof fn lemma_tsel_top(rows: Seq<Row>, sn: spec_fn(int) -> bool, i: int, sel: Seq<usize>)
    requires tsel(rows, sn, i, sel), i <= rows.len(), forall|y: int| #[trigger] sn(y) == (0 <= y < i),
    ensures top_inv(rows, i, sel),
{
    assert forall|x: int| 0 <= x < i && i <= TOPK implies #[trigger] sel.contains(x as usize) by {
        assert(sn(x));
    }
    assert forall|x: int, a: int| 0 <= x < i && !sel.contains(x as usize) && 0 <= a < sel.len()
        implies #[trigger] ccmp(rows, sel[a] as int, x) <= 0 by {
        assert(sn(x));
    }
}

/// Inserting group `x` at position `p` keeps the list sorted and duplicate-free, and its entries are the old ones and
/// `x`.
#[verifier::spinoff_prover]
proof fn lemma_insert(rows: Seq<Row>, sn: spec_fn(int) -> bool, cnt: int, sel: Seq<usize>, x: int, p: int)
    requires
        tsel(rows, sn, cnt, sel), 0 <= x < rows.len(), !sn(x),
        0 <= p <= sel.len(),
        forall|a: int| p <= a < sel.len() ==> ccmp(rows, x, #[trigger] sel[a] as int) < 0,
        p > 0 ==> ccmp(rows, sel[p - 1] as int, x) <= 0,
    ensures ({
        let ins = sel.insert(p, x as usize);
        &&& forall|a: int, b: int| 0 <= a < b < ins.len() ==> ccmp(rows, ins[a] as int, ins[b] as int) <= 0
        &&& ins.no_duplicates()
        &&& forall|y: usize| #[trigger] ins.contains(y) <==> (sel.contains(y) || y == x as usize)
        &&& forall|t: int| 0 <= t < ins.len() ==> (#[trigger] ins[t] as int) < rows.len()
                && (sn(ins[t] as int) || ins[t] as int == x)
    }),
{
    let xu = x as usize;
    let ins = sel.insert(p, xu);
    assert(!sel.contains(xu)) by {
        if sel.contains(xu) {
            let t = choose|t: int| 0 <= t < sel.len() && sel[t] == xu;
            assert(sn(sel[t] as int));
        }
    }
    assert(forall|a: int| 0 <= a < p ==> ins[a] == sel[a]);
    assert(ins[p] == xu);
    assert(forall|a: int| p < a < ins.len() ==> ins[a] == sel[a - 1]);
    assert forall|a: int| 0 <= a < p implies ccmp(rows, sel[a] as int, x) <= 0 by {
        if a < p - 1 {
            lemma_ccmp(rows, sel[a] as int, sel[p - 1] as int, x);
        }
    }
    assert forall|a: int, b: int| 0 <= a < b < ins.len() implies ccmp(rows, ins[a] as int, ins[b] as int) <= 0 by {
        if b < p {
        } else if b == p {
        } else if a < p {
            lemma_ccmp(rows, sel[a] as int, x, sel[b - 1] as int);
        } else if a == p {
            lemma_ccmp(rows, x, sel[b - 1] as int, x);
        } else {
        }
    }
    assert forall|a: int, b: int| 0 <= a < ins.len() && 0 <= b < ins.len() && a != b implies ins[a] != ins[b] by {
        if a == p || b == p {
            if a != p { assert(sel.contains(ins[a])); }
            if b != p { assert(sel.contains(ins[b])); }
        }
    }
    assert forall|y: usize| #[trigger] ins.contains(y) <==> (sel.contains(y) || y == xu) by {
        if ins.contains(y) {
            let t = choose|t: int| 0 <= t < ins.len() && ins[t] == y;
            if t < p { assert(sel[t] == y); } else if t > p { assert(sel[t - 1] == y); }
        }
        if sel.contains(y) {
            let t = choose|t: int| 0 <= t < sel.len() && sel[t] == y;
            if t < p { assert(ins[t] == y); } else { assert(ins[t + 1] == y); }
        }
        if y == xu { assert(ins[p] == y); }
    }
    assert forall|t: int| 0 <= t < ins.len() implies (#[trigger] ins[t] as int) < rows.len()
        && (sn(ins[t] as int) || ins[t] as int == x) by {
        if t != p {
            assert(sel.contains(ins[t]));
            let u = choose|u: int| 0 <= u < sel.len() && sel[u] == ins[t];
            assert(sn(sel[u] as int));
        }
    }
}

/// When the full list loses its last group to `x`: every kept group sorts no later than every unselected seen one.
proof fn lemma_full_unselected(rows: Seq<Row>, sn: spec_fn(int) -> bool, cnt: int, sel: Seq<usize>, x: int, ins: Seq<usize>)
    requires
        tsel(rows, sn, cnt, sel), 0 <= x < rows.len(), !sn(x),
        sel.len() > 0, ins.len() == sel.len() + 1,
        ins[ins.len() - 1] == sel[sel.len() - 1],
        ccmp(rows, x, sel[sel.len() - 1] as int) < 0,
        forall|a: int, b: int| 0 <= a < b < ins.len() ==> ccmp(rows, ins[a] as int, ins[b] as int) <= 0,
        forall|y: usize| #[trigger] ins.contains(y) <==> (sel.contains(y) || y == x as usize),
    ensures ({
        let out = ins.drop_last();
        forall|z: int, a: int| 0 <= z < rows.len() && (sn(z) || z == x) && !out.contains(z as usize) && 0 <= a < out.len()
            ==> #[trigger] ccmp(rows, out[a] as int, z) <= 0
    }),
{
    let out = ins.drop_last();
    let last = sel[sel.len() - 1];
    assert forall|z: int, a: int| 0 <= z < rows.len() && (sn(z) || z == x) && !out.contains(z as usize) && 0 <= a < out.len()
        implies #[trigger] ccmp(rows, out[a] as int, z) <= 0 by {
        let w = out[a];
        assert(w == ins[a]);
        assert(ins.contains(w));
        if z as usize == last {
            assert(ccmp(rows, ins[a] as int, ins[ins.len() - 1] as int) <= 0);
        } else {
            assert(!ins.contains(z as usize)) by {
                if ins.contains(z as usize) {
                    let t = choose|t: int| 0 <= t < ins.len() && ins[t] == z as usize;
                    if t < out.len() { assert(out[t] == z as usize); }
                }
            }
            assert(z != x);
            assert(!sel.contains(z as usize));
            assert(ccmp(rows, sel[sel.len() - 1] as int, z) <= 0);
            assert(sn(last as int));
            if w == x as usize {
                lemma_ccmp(rows, x, last as int, z);
            } else {
                assert(sel.contains(w));
                let u = choose|u: int| 0 <= u < sel.len() && sel[u] == w;
                assert(ccmp(rows, sel[u] as int, z) <= 0);
            }
        }
    }
}

/// Inserting group `x` at position `p`, then dropping the last one when the list held `TOPK`.
proof fn lemma_enter(rows: Seq<Row>, sn: spec_fn(int) -> bool, cnt: int, sel: Seq<usize>, x: int, p: int)
    requires
        tsel(rows, sn, cnt, sel), 0 <= x < rows.len(), !sn(x),
        0 <= p <= sel.len(),
        sel.len() == TOPK ==> p < TOPK,
        forall|a: int| p <= a < sel.len() ==> ccmp(rows, x, #[trigger] sel[a] as int) < 0,
        p > 0 ==> ccmp(rows, sel[p - 1] as int, x) <= 0,
    ensures ({
        let ins = sel.insert(p, x as usize);
        tsel(rows, |y: int| sn(y) || y == x, cnt + 1, if sel.len() == TOPK { ins.drop_last() } else { ins })
    }),
{
    let xu = x as usize;
    let sn2 = |y: int| sn(y) || y == x;
    let ins = sel.insert(p, xu);
    lemma_insert(rows, sn, cnt, sel, x, p);
    if sel.len() < TOPK {
        assert(cnt < TOPK);
        assert forall|z: int| 0 <= z < rows.len() && #[trigger] sn2(z) implies ins.contains(z as usize) by {
            if z != x {
                assert(sel.contains(z as usize));
            }
        }
        assert forall|z: int, a: int| 0 <= z < rows.len() && sn2(z) && !ins.contains(z as usize) && 0 <= a < ins.len()
            implies #[trigger] ccmp(rows, ins[a] as int, z) <= 0 by {
            if z != x { assert(sel.contains(z as usize)); }
        }
        assert(tsel(rows, sn2, cnt + 1, ins));
    } else {
        let out = ins.drop_last();
        assert(ins[ins.len() - 1] == sel[sel.len() - 1]);
        assert(ccmp(rows, x, sel[sel.len() - 1] as int) < 0);
        lemma_full_unselected(rows, sn, cnt, sel, x, ins);
        assert forall|t: int| 0 <= t < out.len() implies (#[trigger] out[t] as int) < rows.len() && sn2(out[t] as int) by {
            assert(out[t] == ins[t]);
        }
        assert forall|a: int, b: int| 0 <= a < b < out.len() implies ccmp(rows, out[a] as int, out[b] as int) <= 0 by {
            assert(out[a] == ins[a] && out[b] == ins[b]);
        }
        assert(out.no_duplicates()) by {
            assert forall|a: int, b: int| 0 <= a < out.len() && 0 <= b < out.len() && a != b implies out[a] != out[b] by {
                assert(out[a] == ins[a] && out[b] == ins[b]);
            }
        }
        assert forall|z: int, a: int| 0 <= z < rows.len() && sn2(z) && !out.contains(z as usize) && 0 <= a < out.len()
            implies #[trigger] ccmp(rows, out[a] as int, z) <= 0 by {
        }
        assert(tsel(rows, sn2, cnt + 1, out));
    }
}

/// Skipping group `x` when the list is full and its last one sorts no later than `x`.
proof fn lemma_skip(rows: Seq<Row>, sn: spec_fn(int) -> bool, cnt: int, sel: Seq<usize>, x: int)
    requires
        tsel(rows, sn, cnt, sel), 0 <= x < rows.len(), !sn(x),
        sel.len() == TOPK,
        ccmp(rows, sel[sel.len() - 1] as int, x) <= 0,
    ensures tsel(rows, |y: int| sn(y) || y == x, cnt + 1, sel),
{
    let sn2 = |y: int| sn(y) || y == x;
    assert(cnt >= TOPK);
    assert forall|t: int| 0 <= t < sel.len() implies (#[trigger] sel[t] as int) < rows.len() && sn2(sel[t] as int) by {}
    assert forall|z: int, a: int| 0 <= z < rows.len() && sn2(z) && !sel.contains(z as usize) && 0 <= a < sel.len()
        implies #[trigger] ccmp(rows, sel[a] as int, z) <= 0 by {
        if z == x {
            if a < sel.len() - 1 {
                lemma_ccmp(rows, sel[a] as int, sel[sel.len() - 1] as int, x);
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------ comparisons

/// `lex_cmp` of the names of supplier rows `s1` and `s2` (`range_cmp`: equal words are stepped over).
pub fn name_cmp(c: &Cols, s1: usize, s2: usize, Ghost(sv): Ghost<StoresView>) -> (r: i8)
    requires cols_ok(*c, sv), s1 < c.ns, s2 < c.ns,
    ensures r as int == lex_cmp(sname(sv, s1 as int), sname(sv, s2 as int)),
{
    let ghost t = sname_col(sv);
    let a1 = c.snoff[s1];
    let b1 = c.snoff[s1 + 1];
    let a2 = c.snoff[s2];
    let b2 = c.snoff[s2 + 1];
    proof {
        assert(0 <= t.offsets[s1 as int] <= t.offsets[s1 + 1] <= t.bytes.len());
        assert(0 <= t.offsets[s2 as int] <= t.offsets[s2 + 1] <= t.bytes.len());
    }
    let blen = c.snb.len();
    let l1 = (b1 - a1) as usize;
    let l2 = (b2 - a2) as usize;
    proof {
        assert(l1 as int == b1 - a1 && l2 as int == b2 - a2 && a1 as usize as int == a1 && a2 as usize as int == a2);
        assert(sname(sv, s1 as int) =~= c.snb@.subrange(a1 as int, a1 + l1));
        assert(sname(sv, s2 as int) =~= c.snb@.subrange(a2 as int, a2 + l2));
    }
    range_cmp(c.snb, a1 as usize, l1, c.snb, a2 as usize, l2)
}

/// The groups' facts the selection needs.
pub open spec fn grp_rows_ok(c: Cols, m: SupMap, grep: Seq<usize>, gt: Seq<u64>, sv: StoresView) -> bool {
    &&& cols_ok(c, sv)
    &&& grep.len() == gt.len()
    &&& forall|g: int| 0 <= g < grep.len() ==> (#[trigger] grep[g]) < m.nsel
    &&& m.nsel == m.sel@.len()
    &&& forall|ci: int| 0 <= ci < m.nsel ==> (#[trigger] m.sel@[ci]) < c.ns
}

/// Group `g1` sorts strictly before group `g2`.
fn before(c: &Cols, m: &SupMap, grep: &Vec<usize>, gt: &Vec<u64>, g1: usize, g2: usize, Ghost(sv): Ghost<StoresView>) -> (b: bool)
    requires grp_rows_ok(*c, *m, grep@, gt@, sv), g1 < grep@.len(), g2 < grep@.len(),
    ensures b == (ccmp(grows(sv, *m, grep@, gt@), g1 as int, g2 as int) < 0),
{
    let ghost rows = grows(sv, *m, grep@, gt@);
    proof {
        reveal(ccmp);
        lemma_row_cmp(gname(sv, *m, grep@[g1 as int] as int), gt@[g1 as int] as int, gname(sv, *m, grep@[g2 as int] as int),
            gt@[g2 as int] as int);
        assert(rows[g1 as int] == grow(sv, *m, grep@, gt@, g1 as int));
        assert(rows[g2 as int] == grow(sv, *m, grep@, gt@, g2 as int));
    }
    if gt[g1] > gt[g2] {
        true
    } else if gt[g1] < gt[g2] {
        false
    } else {
        name_cmp(c, m.sel[grep[g1]], m.sel[grep[g2]], Ghost(sv)) < 0
    }
}

/// Every group row has the ORDER BY key families.
pub proof fn lemma_grows_ok(sv: StoresView, m: SupMap, grep: Seq<usize>, gt: Seq<u64>)
    ensures rows_ok(grows(sv, m, grep, gt)),
{
    let rows = grows(sv, m, grep, gt);
    assert forall|i: int| 0 <= i < rows.len() implies keys_ok(q_order_keys(), ofams(), #[trigger] rows[i]) by {
        lemma_row_keys_ok(gname(sv, m, grep[i] as int), gt[i] as int);
    }
}

/// Offers group `x` (not seen before) to the selection `sel`: a group that does not sort before the last of a full
/// list costs one comparison; any other finds its place by bisection (at most `log2(TOPK) + 1` comparisons), and the
/// list shifts (at most `TOPK` indices).
fn offer(c: &Cols, m: &SupMap, grep: &Vec<usize>, gt: &Vec<u64>, sel: &mut Vec<usize>, x: usize,
    Ghost(sv): Ghost<StoresView>, Ghost(sn): Ghost<spec_fn(int) -> bool>, Ghost(cnt): Ghost<int>)
    requires
        grp_rows_ok(*c, *m, grep@, gt@, sv), tsel(grows(sv, *m, grep@, gt@), sn, cnt, old(sel)@),
        x < grep@.len(), !sn(x as int),
    ensures tsel(grows(sv, *m, grep@, gt@), |y: int| sn(y) || y == x as int, cnt + 1, final(sel)@),
{
    let ghost rows = grows(sv, *m, grep@, gt@);
    let k = sel.len();
    let full = k == TOPK;
    if full {
        if !before(c, m, grep, gt, x, sel[k - 1], Ghost(sv)) {
            proof {
                lemma_ccmp(rows, x as int, sel@[k - 1] as int, x as int);
                lemma_skip(rows, sn, cnt, sel@, x as int);
            }
            return;
        }
    }
    // the first position whose group sorts after `x`: 0 when `x` sorts before the first (groups that arrive in
    // ORDER BY order), else by bisection
    let mut lo: usize = 0;
    let mut hi: usize = k;
    if k > 0 && before(c, m, grep, gt, x, sel[0], Ghost(sv)) {
        proof {
            assert forall|a: int| 0 <= a < k implies ccmp(rows, x as int, #[trigger] sel@[a] as int) < 0 by {
                if a > 0 { lemma_ccmp(rows, x as int, sel@[0] as int, sel@[a] as int); }
            }
        }
        hi = 0;
    }
    while lo < hi
        invariant
            grp_rows_ok(*c, *m, grep@, gt@, sv), rows == grows(sv, *m, grep@, gt@), tsel(rows, sn, cnt, sel@),
            k == sel@.len(), x < grep@.len(), lo <= hi <= k,
            full == (k == TOPK), full ==> ccmp(rows, x as int, sel@[k - 1] as int) < 0,
            forall|a: int| 0 <= a < lo ==> ccmp(rows, #[trigger] sel@[a] as int, x as int) <= 0,
            forall|a: int| hi <= a < k ==> ccmp(rows, x as int, #[trigger] sel@[a] as int) < 0,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if before(c, m, grep, gt, x, sel[mid], Ghost(sv)) {
            proof {
                assert forall|a: int| mid <= a < k implies ccmp(rows, x as int, #[trigger] sel@[a] as int) < 0 by {
                    if a > mid { lemma_ccmp(rows, x as int, sel@[mid as int] as int, sel@[a] as int); }
                }
            }
            hi = mid;
        } else {
            proof {
                lemma_ccmp(rows, x as int, sel@[mid as int] as int, x as int);
                assert forall|a: int| 0 <= a < mid + 1 implies ccmp(rows, #[trigger] sel@[a] as int, x as int) <= 0 by {
                    if a < mid { lemma_ccmp(rows, sel@[a] as int, sel@[mid as int] as int, x as int); }
                }
            }
            lo = mid + 1;
        }
    }
    proof {
        if full && lo == k {
            lemma_ccmp(rows, x as int, sel@[k - 1] as int, x as int);
            assert(ccmp(rows, sel@[k - 1] as int, x as int) <= 0);
        }
        lemma_enter(rows, sn, cnt, sel@, x as int, lo as int);
    }
    sel.insert(lo, x);
    if full {
        let _ = sel.pop();
    }
}

/// The selection over the groups `[lo, hi)`, one offer per group.
pub fn top_range(c: &Cols, m: &SupMap, grep: &Vec<usize>, gt: &Vec<u64>, lo: usize, hi: usize, Ghost(sv): Ghost<StoresView>)
    -> (sel: Vec<usize>)
    requires grp_rows_ok(*c, *m, grep@, gt@, sv), lo <= hi <= grep@.len(),
    ensures tsel(grows(sv, *m, grep@, gt@), |y: int| lo as int <= y < hi as int, hi - lo, sel@),
{
    let ghost rows = grows(sv, *m, grep@, gt@);
    let ng = grep.len();
    proof {
        assert(rows.len() == ng);
        lemma_grows_ok(sv, *m, grep@, gt@);
        let sn0 = |y: int| lo as int <= y < lo as int;
        assert forall|y: int| !#[trigger] sn0(y) by {}
        lemma_tsel_empty(rows, sn0);
    }
    let mut sel: Vec<usize> = Vec::new();
    let mut i: usize = lo;
    while i < hi
        invariant
            grp_rows_ok(*c, *m, grep@, gt@, sv), rows == grows(sv, *m, grep@, gt@), lo <= i <= hi, hi <= grep@.len(),
            tsel(rows, |y: int| lo as int <= y < i as int, i - lo, sel@),
        decreases hi - i,
    {
        let ghost sn = |y: int| lo as int <= y < i as int;
        offer(c, m, grep, gt, &mut sel, i, Ghost(sv), Ghost(sn), Ghost(i - lo));
        proof {
            lemma_tsel_ext(rows, |y: int| sn(y) || y == i as int, |y: int| lo as int <= y < i + 1, i + 1 - lo, sel@);
        }
        i = i + 1;
    }
    sel
}

/// The selection over the groups `[lo, hi)` in a task.
pub struct TopTask {
    pub c: Cols,
    pub m: Arc<SupMap>,
    pub grep: Arc<Vec<usize>>,
    pub gt: Arc<Vec<u64>>,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for TopTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool {
        &&& grp_rows_ok(self.c, *self.m, self.grep@, self.gt@, self.sv@)
        &&& self.lo <= self.hi <= self.grep@.len()
    }

    open spec fn post(&self, out: Vec<usize>) -> bool {
        tsel(grows(self.sv@, *self.m, self.grep@, self.gt@), |y: int| self.lo as int <= y < self.hi as int,
            self.hi - self.lo, out@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<usize>) {
        let TopTask { c, m, grep, gt, lo, hi, sv } = self;
        top_range(&c, &*m, &*grep, &*gt, lo, hi, sv)
    }
}

/// Groups below which one serial selection is used, and groups per selection task at least.
pub const TOP_PAR_GROUPS: usize = 8192;
pub const TOP_TASK_GROUPS: usize = 2048;

/// `y` is one of the first `j` candidates.
pub open spec fn in_pre(cand: Seq<usize>, j: int, y: int) -> bool {
    exists|jj: int| 0 <= jj < j && #[trigger] cand[jj] as int == y
}

/// The first `min(TOPK, |groups|)` groups in ORDER BY order (indices into the groups): one selection per range of
/// groups (in parallel tasks when there are many groups), then one selection over the ranges' selections.
pub fn top(c: &Cols, marc: &Arc<SupMap>, ga: &Arc<Vec<usize>>, gta: &Arc<Vec<u64>>, workers: usize,
    dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>) -> (r: Result<Vec<usize>, WorkerFailure>)
    requires grp_rows_ok(*c, **marc, ga@, gta@, sv), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(sel) ==> top_inv(grows(sv, **marc, ga@, gta@), ga@.len() as int, sel@),
{
    let m: &SupMap = &**marc;
    let grep: &Vec<usize> = &**ga;
    let gt: &Vec<u64> = &**gta;
    let n = grep.len();
    let ghost rows = grows(sv, *m, grep@, gt@);
    proof { lemma_grows_ok(sv, *m, grep@, gt@); }
    // groups per task shrink with the names' length (`name_weight`)
    let w = name_weight(c);
    let par_min: usize = if TOP_PAR_GROUPS / w < 2 { 2 } else { TOP_PAR_GROUPS / w };
    let per_task: usize = if TOP_TASK_GROUPS / w < 1 { 1 } else { TOP_TASK_GROUPS / w };
    if workers == 1 || n < par_min {
        let sel = top_range(c, m, grep, gt, 0, n, Ghost(sv));
        proof { lemma_tsel_top(rows, |y: int| 0 <= y < n as int, n as int, sel@); }
        return Ok(sel);
    }
    let want = n / per_task;
    let nt: usize = if want < 1 { 1 } else if want < workers { want } else { workers };
    let lb = split(n, nt);
    let mut tasks: Vec<TopTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            grp_rows_ok(*c, **marc, ga@, gta@, sv), n == ga@.len(), 1 <= nt <= 64, t <= nt, bnd_ok(lb@, nt as int, n as int),
            tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && *tasks@[u].m == **marc && tasks@[u].grep@ == ga@
                && tasks@[u].gt@ == gta@ && tasks@[u].lo == lb@[u] && tasks@[u].hi == lb@[u + 1] && tasks@[u].sv@ == sv,
        decreases nt - t,
    {
        proof { assert(lb@[t as int] <= lb@[t + 1]); }
        tasks.push(TopTask { c: *c, m: marc.clone(), grep: ga.clone(), gt: gta.clone(), lo: lb[t], hi: lb[t + 1], sv: Ghost(sv) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) { Ok(v) => v, Err(e) => return Err(e) };
    let ghost os: Seq<Seq<usize>> = outs@.map_values(|v: Vec<usize>| v@);
    proof {
        assert forall|u: int| 0 <= u < nt implies tsel(rows, |y: int| lb@[u] as int <= y < lb@[u + 1] as int,
            lb@[u + 1] - lb@[u], #[trigger] os[u]) by {
            assert(tv[u].post(outs@[u]));
        }
    }
    // the candidates: the ranges' selections in range order
    let mut cand: Vec<usize> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            1 <= nt <= 64, t <= nt, bnd_ok(lb@, nt as int, n as int), n == rows.len(), outs@.len() == nt,
            os == outs@.map_values(|v: Vec<usize>| v@),
            forall|u: int| 0 <= u < nt ==> tsel(rows, |y: int| lb@[u] as int <= y < lb@[u + 1] as int,
                lb@[u + 1] - lb@[u], #[trigger] os[u]),
            cand@.no_duplicates(),
            forall|j: int| 0 <= j < cand@.len() ==> (#[trigger] cand@[j] as int) < lb@[t as int],
            forall|u: int, a: int| 0 <= u < t && 0 <= a < os[u].len() ==> cand@.contains(#[trigger] os[u][a]),
            cand@.len() <= lb@[t as int],
            (if cand@.len() <= TOPK { cand@.len() as int } else { TOPK as int })
                == (if lb@[t as int] <= TOPK { lb@[t as int] as int } else { TOPK as int }),
        decreases nt - t,
    {
        let o: &Vec<usize> = &outs[t];
        let ghost c0 = cand@;
        let ghost ot = os[t as int];
        proof { assert(o@ == ot); assert(lb@[t as int] <= lb@[t + 1]); }
        let mut a: usize = 0;
        while a < o.len()
            invariant
                o@ == ot, a <= ot.len(), cand@.len() == c0.len() + a,
                tsel(rows, |y: int| lb@[t as int] as int <= y < lb@[t + 1] as int, lb@[t + 1] - lb@[t as int], ot),
                forall|j: int| 0 <= j < c0.len() ==> (#[trigger] c0[j] as int) < lb@[t as int],
                c0.no_duplicates(), lb@[t as int] <= lb@[t + 1],
                forall|j: int| 0 <= j < c0.len() ==> #[trigger] cand@[j] == c0[j],
                forall|j: int| 0 <= j < a ==> #[trigger] cand@[c0.len() + j] == ot[j],
                cand@.no_duplicates(),
                forall|j: int| 0 <= j < cand@.len() ==> (#[trigger] cand@[j] as int) < lb@[t + 1],
            decreases ot.len() - a,
        {
            let ghost cb = cand@;
            proof {
                assert(lb@[t as int] as int <= ot[a as int] as int);
                assert forall|j: int| 0 <= j < cb.len() implies #[trigger] cb[j] != ot[a as int] by {
                    if j >= c0.len() {
                        assert(cand@[c0.len() + (j - c0.len())] == ot[j - c0.len()]);
                    }
                }
            }
            cand.push(o[a]);
            proof {
                assert forall|j: int, l: int| 0 <= j < cand@.len() && 0 <= l < cand@.len() && j != l
                    implies cand@[j] != cand@[l] by {
                    if j < cb.len() && l < cb.len() { assert(cand@[j] == cb[j] && cand@[l] == cb[l]); }
                    else if j < cb.len() { assert(cand@[j] == cb[j]); }
                    else if l < cb.len() { assert(cand@[l] == cb[l]); }
                }
            }
            a = a + 1;
        }
        proof {
            assert forall|u: int, b: int| 0 <= u < t + 1 && 0 <= b < os[u].len() implies cand@.contains(#[trigger] os[u][b]) by {
                if u == t as int {
                    assert(cand@[c0.len() + b] == ot[b]);
                } else {
                    assert(c0.contains(os[u][b]));
                    let j = choose|j: int| 0 <= j < c0.len() && c0[j] == os[u][b];
                    assert(cand@[j] == c0[j]);
                }
            }
        }
        t = t + 1;
    }
    // the selection over the candidates
    let mut sel: Vec<usize> = Vec::new();
    proof { lemma_tsel_empty(rows, |y: int| in_pre(cand@, 0, y)); }
    let mut j: usize = 0;
    while j < cand.len()
        invariant
            grp_rows_ok(*c, *m, grep@, gt@, sv), rows == grows(sv, *m, grep@, gt@), n == rows.len(),
            cand@.no_duplicates(), forall|l: int| 0 <= l < cand@.len() ==> (#[trigger] cand@[l] as int) < n,
            j <= cand@.len(), tsel(rows, |y: int| in_pre(cand@, j as int, y), j as int, sel@),
        decreases cand@.len() - j,
    {
        let ghost sn = |y: int| in_pre(cand@, j as int, y);
        let x = cand[j];
        proof {
            if in_pre(cand@, j as int, x as int) {
                let jj = choose|jj: int| 0 <= jj < j && #[trigger] cand@[jj] as int == x as int;
            }
        }
        offer(c, m, grep, gt, &mut sel, x, Ghost(sv), Ghost(sn), Ghost(j as int));
        proof {
            assert forall|y: int| (sn(y) || y == x as int) == #[trigger] in_pre(cand@, j + 1, y) by {
                if in_pre(cand@, j + 1, y) {
                    let jj = choose|jj: int| 0 <= jj < j + 1 && #[trigger] cand@[jj] as int == y;
                    if jj < j { assert(in_pre(cand@, j as int, y)); }
                }
                if sn(y) {
                    let jj = choose|jj: int| 0 <= jj < j && #[trigger] cand@[jj] as int == y;
                    assert(cand@[jj] as int == y);
                }
                if y == x as int { assert(cand@[j as int] as int == y); }
            }
            lemma_tsel_ext(rows, |y: int| sn(y) || y == x as int, |y: int| in_pre(cand@, j + 1, y), j + 1, sel@);
        }
        j = j + 1;
    }
    proof { lemma_top_merge(rows, lb@, nt as int, n as int, os, cand@, sel@); }
    Ok(sel)
}

/// A duplicate-free list inside another one and no shorter holds all of its entries (by the sets' sizes).
pub proof fn lemma_cover(a: Seq<usize>, b: Seq<usize>)
    requires a.no_duplicates(), b.no_duplicates(), forall|y: usize| a.contains(y) ==> b.contains(y), a.len() >= b.len(),
    ensures forall|y: usize| b.contains(y) ==> a.contains(y),
{
    a.unique_seq_to_set();
    b.unique_seq_to_set();
    assert forall|y: usize| b.contains(y) implies a.contains(y) by {
        if !a.contains(y) {
            let bs = b.to_set().remove(y);
            assert(a.to_set().subset_of(bs));
            assert(b.to_set().contains(y));
            lemma_len_subset(a.to_set(), bs);
            assert(bs.len() == b.to_set().len() - 1);
        }
    }
}

/// Each index below `lb[u]` lies in one of the first `u` ranges.
proof fn lemma_find_range_to(lb: Seq<usize>, nt: int, n: int, x: int, u: int)
    requires bnd_ok(lb, nt, n), 0 <= x, 0 <= u <= nt, x < lb[u],
    ensures exists|v: int| 0 <= v < u && lb[v] as int <= x < #[trigger] lb[v + 1] as int,
    decreases u,
{
    if u == 0 {
        assert(lb[0] == 0);
    } else if lb[u - 1] as int <= x {
        assert(lb[(u - 1) + 1] as int > x);
    } else {
        lemma_find_range_to(lb, nt, n, x, u - 1);
    }
}

/// Each index below `n` lies in one of the ranges.
pub proof fn lemma_find_range(lb: Seq<usize>, nt: int, n: int, x: int)
    requires bnd_ok(lb, nt, n), 0 <= nt, 0 <= x < n,
    ensures exists|u: int| 0 <= u < nt && lb[u] as int <= x < #[trigger] lb[u + 1] as int,
{
    assert(lb[nt] as int == n);
    assert(x < lb[nt]);
    lemma_find_range_to(lb, nt, n, x, nt);
}

/// The range bounds ascend.
pub proof fn lemma_bnd_mono(lb: Seq<usize>, nt: int, n: int, s: int, t: int)
    requires bnd_ok(lb, nt, n), 0 <= s <= t <= nt,
    ensures lb[s] <= lb[t],
    decreases t - s,
{
    if s < t {
        lemma_bnd_mono(lb, nt, n, s, t - 1);
        assert(lb[t - 1] <= lb[(t - 1) + 1]);
    }
}

/// The merge: the ranges' selections `os` hold every group of their range that can be among the first `TOPK`, so the
/// selection over all of them (`sel`, over the candidates `cand`) is the selection over all groups. A group outside
/// the candidates was beaten by the `TOPK` groups of its range's selection: one of them is not selected and sorts no
/// earlier than `sel`'s groups, or all of them are selected, and then they are all of `sel`.
pub proof fn lemma_top_merge(rows: Seq<Row>, lb: Seq<usize>, nt: int, n: int, os: Seq<Seq<usize>>, cand: Seq<usize>, sel: Seq<usize>)
    requires
        rows.len() == n, bnd_ok(lb, nt, n), os.len() == nt,
        forall|u: int| 0 <= u < nt ==> tsel(rows, |y: int| lb[u] as int <= y < lb[u + 1] as int, lb[u + 1] - lb[u], #[trigger] os[u]),
        cand.no_duplicates(),
        forall|u: int, a: int| 0 <= u < nt && 0 <= a < os[u].len() ==> cand.contains(#[trigger] os[u][a]),
        cand.len() <= n,
        (if cand.len() <= TOPK { cand.len() as int } else { TOPK as int }) == (if n <= TOPK { n } else { TOPK as int }),
        tsel(rows, |y: int| in_pre(cand, cand.len() as int, y), cand.len() as int, sel),
    ensures top_inv(rows, n, sel),
{
    let sn = |y: int| in_pre(cand, cand.len() as int, y);
    // a group of the candidates is seen by the merge
    assert forall|y: usize| #[trigger] cand.contains(y) implies sn(y as int) by {
        let j = choose|j: int| 0 <= j < cand.len() && cand[j] == y;
        assert(cand[j] as int == y as int);
    }
    assert forall|t: int| 0 <= t < sel.len() implies (#[trigger] sel[t] as int) < n by {}
    if n <= TOPK {
        assert forall|x: int| 0 <= x < n implies #[trigger] sel.contains(x as usize) by {
            lemma_find_range(lb, nt, n, x);
            let u = choose|u: int| 0 <= u < nt && lb[u] as int <= x < #[trigger] lb[u + 1] as int;
            let su = |y: int| lb[u] as int <= y < lb[u + 1] as int;
            assert(tsel(rows, su, lb[u + 1] - lb[u], os[u]));
            assert(lb[u + 1] <= n) by { assert(lb[u + 1] <= n); }
            assert(su(x));
            assert(os[u].contains(x as usize));
            let a = choose|a: int| 0 <= a < os[u].len() && os[u][a] == x as usize;
            assert(cand.contains(os[u][a]));
            assert(sn(x));
        }
    }
    assert forall|x: int, a: int| 0 <= x < n && !sel.contains(x as usize) && 0 <= a < sel.len()
        implies #[trigger] ccmp(rows, sel[a] as int, x) <= 0 by {
        if cand.contains(x as usize) {
            assert(sn(x));
        } else {
            lemma_find_range(lb, nt, n, x);
            let u = choose|u: int| 0 <= u < nt && lb[u] as int <= x < #[trigger] lb[u + 1] as int;
            let su = |y: int| lb[u] as int <= y < lb[u + 1] as int;
            let ou = os[u];
            assert(tsel(rows, su, lb[u + 1] - lb[u], ou));
            assert(su(x));
            assert(!ou.contains(x as usize)) by {
                if ou.contains(x as usize) {
                    let b = choose|b: int| 0 <= b < ou.len() && ou[b] == x as usize;
                    assert(cand.contains(os[u][b]));
                }
            }
            assert(lb[u + 1] - lb[u] > TOPK);
            assert(ou.len() == TOPK);
            if exists|b: int| 0 <= b < ou.len() && !sel.contains(#[trigger] ou[b]) {
                let b = choose|b: int| 0 <= b < ou.len() && !sel.contains(#[trigger] ou[b]);
                let q = ou[b];
                assert(cand.contains(os[u][b]));
                assert(sn(q as int));
                assert((q as int) < n);
                assert(ccmp(rows, sel[a] as int, q as int) <= 0);
                assert(ccmp(rows, ou[b] as int, x) <= 0);
                lemma_ccmp(rows, sel[a] as int, q as int, x);
            } else {
                assert forall|y: usize| ou.contains(y) implies sel.contains(y) by {
                    let b = choose|b: int| 0 <= b < ou.len() && ou[b] == y;
                }
                lemma_cover(ou, sel);
                assert(sel.contains(sel[a]));
                assert(ou.contains(sel[a]));
                let b = choose|b: int| 0 <= b < ou.len() && ou[b] == sel[a];
                assert(ccmp(rows, ou[b] as int, x) <= 0);
            }
        }
    }
}

} // verus!
