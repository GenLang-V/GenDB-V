//! The order-first lineitem scan, for order keys in key order and lineitems clustered by order (the plan picks it
//! when its samples say so; nothing here depends on it for correctness):
//!
//! 1. `stage_o`: each row's order through a cursor (`Cur`): the row of the previous key, else a gallop forward from
//!    it, else the index's own search (`seek`); the cursor caches whether that order is dated inside the window and
//!    has a customer of region `$2` (`cur_ok`), so a run of rows of one order costs one comparison each;
//! 2. `part_o`: the exact part test of the remaining rows;
//! 3. `stages::stage3` with the customers known to be in region `$2` (only the supplier remains).
//!
//! On a `GUESS` order index a key that `seek` does not find makes the scan give up (`None`), as in `stages`.
use vstd::prelude::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::agent::tables::*;
use crate::agent::line::*;
use crate::agent::cols::*;
use crate::agent::lookup::*;
use crate::agent::acc::*;
use crate::agent::cset::*;
use crate::agent::stages::*;
use crate::agent::common::bits::word_bit;
use crate::agent::common::keyindex::*;

verus! {

/// A row holding `k`: galloping forward from row `from` when its key is below `k`, else the index's own search.
/// `None` on a checked index: no selected row holds `k`.
pub fn seek(ix: &KeyIndex, k: i64, from: usize) -> (r: Option<usize>)
    requires index_ok(*ix),
    ensures
        r matches Some(j) ==> j < ix.n && ix.keys@[j as int] == k,
        r is None && ix.mode != GUESS ==> forall|x: int| 0 <= x < ix.n && #[trigger] word_bit(ix.sel@, x) ==> ix.keys@[x] != k,
    no_unwind
{
    let n = ix.n;
    let keys = ix.keys;
    if from < n && keys[from] < k {
        // the first step whose key is not below `k` (or the end)
        let mut a = from;
        let mut s: usize = 1;
        let mut hi = n;
        let mut go = true;
        while go
            invariant keys@.len() == n, n == ix.n, a < n, s >= 1, !go ==> a < hi <= n,
            decreases n - a + (if go { 1int } else { 0int }),
        {
            let t = if n - a > s { a + s } else { n };
            if t == n || keys[t] >= k {
                hi = t;
                go = false;
            } else {
                a = t;
                if s <= n / 2 { s = s * 2; }
            }
        }
        // binary search of `a + 1 .. hi`
        let mut lo = a + 1;
        let mut h = hi;
        while lo < h
            invariant keys@.len() == n, a < lo <= h, h <= hi, hi <= n,
            decreases h - lo,
        {
            let mid = lo + (h - lo) / 2;
            if keys[mid] < k { lo = mid + 1; } else { h = mid; }
        }
        if lo < n && keys[lo] == k {
            return Some(lo);
        }
    }
    if ix.mode == GUESS {
        probe(ix, k)
    } else {
        lookup(ix, k)
    }
}

/// The orders row of the previous key and whether its order is selected (dated inside the window, customer in
/// region `$2`).
#[derive(Clone, Copy)]
pub struct Cur {
    pub ok: bool,
    pub j: usize,
    pub k: i64,
    pub q: bool,
}

/// Orders row `j` is dated inside the window and its customer is in region `$2`.
pub open spec fn ord_q(sv: StoresView, ps: Seq<Literal>, j: int) -> bool {
    date_in(o_date(sv)[j]) && ckey_in(sv, ps, o_cust(sv)[j] as int)
}

pub open spec fn cur_ok(cur: Cur, sv: StoresView, ps: Seq<Literal>) -> bool {
    cur.ok ==> cur.j < n_o(sv) && o_key(sv)[cur.j as int] == cur.k && cur.q == ord_q(sv, ps, cur.j as int)
}

/// The listed rows' orders hold their keys and are selected.
pub open spec fn qords_ok(sv: StoresView, ps: Seq<Literal>, s: Seq<usize>, ords: Seq<usize>, n: int) -> bool {
    &&& n <= ords.len()
    &&& forall|x: int| 0 <= x < n ==> (#[trigger] ords[x]) < n_o(sv) && o_key(sv)[ords[x] as int] == l_okey(sv)[s[x] as int]
            && ord_q(sv, ps, ords[x] as int)
}

/// The order of a qualifying row is selected.
proof fn lemma_q_ordq(sv: StoresView, ps: Seq<Literal>, l: int)
    requires line_q(sv, ps, l),
    ensures
        0 <= line_tup(sv, ps, l).o < n_o(sv),
        o_key(sv)[line_tup(sv, ps, l).o] == l_okey(sv)[l],
        ord_q(sv, ps, line_tup(sv, ps, l).o),
{
    let t = line_tup(sv, ps, l);
    assert(tup_ok(sv, ps, l, t));
    assert(reg_hit(sv, ps, t.r, t.n1));
    assert(in_region(sv, ps, t.n1));
    assert(cust_in(sv, ps, t.c));
    assert(c_key(sv)[t.c] as int == o_cust(sv)[t.o] as int);
}

/// Stage O: the rows of `b..e` whose order is selected, with their orders rows; the cursor carries over between
/// blocks. `false`: a `GUESS` probe missed.
pub fn stage_o<const N: usize>(c: &Cols, d: &Dir, b: usize, e: usize, rows: &mut [usize; N], ords: &mut [usize; N], cur0: Cur,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (res: (usize, Cur, bool))
    requires scan_ok(*c, *d, sv, ps), b <= e <= c.nl, e - b <= N, cur_ok(cur0, sv, ps),
    ensures
        cur_ok(res.1, sv, ps),
        (*d.oix).mode != GUESS ==> res.2,
        res.2 ==> list_ok(final(rows)@, res.0 as int, b as int, e as int),
        res.2 ==> covers(sv, ps, final(rows)@, res.0 as int, b as int, e as int),
        res.2 ==> qords_ok(sv, ps, final(rows)@, final(ords)@, res.0 as int),
    no_unwind
{
    let mut cur = cur0;
    let mut m: usize = 0;
    let mut i = b;
    while i < e
        invariant
            scan_ok(*c, *d, sv, ps), b <= i <= e, e <= c.nl, e - b <= N, cur_ok(cur, sv, ps),
            rows@.len() == N, ords@.len() == N, m <= i - b,
            list_ok(rows@, m as int, b as int, i as int),
            covers(sv, ps, rows@, m as int, b as int, i as int),
            qords_ok(sv, ps, rows@, ords@, m as int),
        decreases e - i,
    {
        let k = c.l_ok[i];
        let mut have = cur.ok && cur.k == k;
        if !have {
            // both columns in key order: the next orders row is the usual one
            let nx = if cur.ok && cur.j < c.no - 1 { cur.j + 1 } else { c.no };
            let found = if nx < c.no && c.o_key[nx] == k {
                Some(nx)
            } else {
                let from = if cur.ok { cur.j } else { c.no };
                seek(&*d.oix, k, from)
            };
            match found {
                Some(j) => {
                    let dt = c.o_date[j];
                    let q = 9131 <= dt && dt <= 9861 && cset_has(&*d.cs, c.o_cust[j], Ghost(sv), Ghost(ps));
                    cur = Cur { ok: true, j, k, q };
                    have = true;
                },
                None => {
                    if d.oix.mode == GUESS {
                        return (m, cur, false);
                    }
                    proof {
                        if line_q(sv, ps, i as int) {
                            lemma_q_ordq(sv, ps, i as int);
                            let t = line_tup(sv, ps, i as int);
                            assert(ord_sel(sv, ps, t.o)) by {
                                let cc = choose|cc: int| 0 <= cc < n_c(sv) && c_key(sv)[cc] as int == o_cust(sv)[t.o] as int
                                    && #[trigger] cust_in(sv, ps, cc);
                                assert(c_key(sv)[cc] == o_cust(sv)[t.o]);
                            }
                            lemma_q_okf(sv, ps, (**d.kf)@, d.kfon, i as int);
                            assert(dsel(sv, ps, (**d.kf)@, d.kfon, t.o));
                            assert(word_bit((*d.oix).sel@, t.o));
                        }
                    }
                },
            }
        }
        let ghost rows0 = rows@;
        let ghost ords0 = ords@;
        let take = have && cur.q;
        if take {
            rows[m] = i;
            ords[m] = cur.j;
        }
        proof {
            if line_q(sv, ps, i as int) {
                lemma_q_ordq(sv, ps, i as int);
                let t = line_tup(sv, ps, i as int);
                if have {
                    assert(o_key(sv)[t.o] == o_key(sv)[cur.j as int]);
                    assert(t.o == cur.j);
                }
                assert(take);
            }
            let mm: int = if take { m + 1 } else { m as int };
            assert forall|x: int, y: int| 0 <= x < y < mm implies rows@[x] < rows@[y] by {
                if take && y == m { assert(rows@[x] == rows0[x]); } else { assert(rows@[x] == rows0[x] && rows@[y] == rows0[y]); }
            }
            assert forall|x: int| 0 <= x < mm implies b <= #[trigger] rows@[x] < i + 1 by {
                if !(take && x == m) { assert(rows@[x] == rows0[x]); }
            }
            assert forall|r: int| b <= r < i + 1 && #[trigger] line_q(sv, ps, r) implies exists|x: int| 0 <= x < mm && rows@[x] == r by {
                if r < i {
                    let x = choose|x: int| 0 <= x < m && rows0[x] == r;
                    assert(rows@[x] == rows0[x]);
                } else {
                    assert(rows@[m as int] == r);
                }
            }
            assert forall|x: int| 0 <= x < mm implies (#[trigger] ords@[x]) < n_o(sv) && o_key(sv)[ords@[x] as int] == l_okey(sv)[rows@[x] as int]
                && ord_q(sv, ps, ords@[x] as int) by {
                if !(take && x == m) { assert(rows@[x] == rows0[x] && ords@[x] == ords0[x]); }
            }
        }
        if take {
            m = m + 1;
        }
        i = i + 1;
    }
    (m, cur, true)
}

/// The exact part test of the listed rows, keeping their orders.
pub fn part_o<const N: usize>(c: &Cols, d: &Dir, rows: &[usize; N], ords: &[usize; N], m: usize, b: usize, e: usize,
    out: &mut [usize; N], oout: &mut [usize; N], Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (n: usize)
    requires
        scan_ok(*c, *d, sv, ps), b <= e <= c.nl,
        list_ok(rows@, m as int, b as int, e as int), covers(sv, ps, rows@, m as int, b as int, e as int),
        qords_ok(sv, ps, rows@, ords@, m as int), m <= N,
    ensures
        list_ok(final(out)@, n as int, b as int, e as int),
        covers(sv, ps, final(out)@, n as int, b as int, e as int),
        all_part(sv, ps, final(out)@, n as int),
        qords_ok(sv, ps, final(out)@, final(oout)@, n as int),
    no_unwind
{
    let mut n: usize = 0;
    let mut t: usize = 0;
    while t < m
        invariant
            scan_ok(*c, *d, sv, ps), b <= e <= c.nl,
            list_ok(rows@, m as int, b as int, e as int), covers(sv, ps, rows@, m as int, b as int, e as int),
            qords_ok(sv, ps, rows@, ords@, m as int), m <= N,
            out@.len() == N, oout@.len() == N, n <= t <= m,
            list_ok(out@, n as int, b as int, e as int),
            forall|x: int| 0 <= x < n ==> exists|y: int| 0 <= y < t && #[trigger] out@[x] == rows@[y],
            forall|r: int| b <= r < e && #[trigger] line_q(sv, ps, r) ==>
                (exists|x: int| 0 <= x < n && out@[x] == r) || (exists|y: int| t <= y < m && rows@[y] == r),
            all_part(sv, ps, out@, n as int),
            qords_ok(sv, ps, out@, oout@, n as int),
        decreases m - t,
    {
        let i = rows[t];
        let hit = part_test(c, d, i, Ghost(sv), Ghost(ps));
        let ghost out0 = out@;
        let ghost oout0 = oout@;
        if hit {
            out[n] = i;
            oout[n] = ords[t];
        }
        proof {
            if !hit && line_q(sv, ps, i as int) {
                lemma_q_part(sv, ps, i as int);
            }
            let nn: int = if hit { n + 1 } else { n as int };
            assert forall|x: int| 0 <= x < nn implies exists|y: int| 0 <= y < t + 1 && #[trigger] out@[x] == rows@[y] by {
                if hit && x == n {
                    assert(out@[x] == rows@[t as int]);
                } else {
                    let y = choose|y: int| 0 <= y < t && #[trigger] out0[x] == rows@[y];
                    assert(out@[x] == out0[x]);
                }
            }
            assert forall|x: int, y: int| 0 <= x < y < nn implies out@[x] < out@[y] by {
                if hit && y == n {
                    let z = choose|z: int| 0 <= z < t && #[trigger] out0[x] == rows@[z];
                    assert(rows@[z] < rows@[t as int]);
                    assert(out@[x] == out0[x]);
                } else {
                    assert(out@[x] == out0[x] && out@[y] == out0[y]);
                }
            }
            assert forall|x: int| 0 <= x < nn implies b <= #[trigger] out@[x] < e by {
                if !(hit && x == n) { assert(out@[x] == out0[x]); }
            }
            assert forall|r: int| b <= r < e && #[trigger] line_q(sv, ps, r) implies
                (exists|x: int| 0 <= x < nn && out@[x] == r) || (exists|y: int| t + 1 <= y < m && rows@[y] == r) by {
                if exists|x: int| 0 <= x < n && out0[x] == r {
                    let x = choose|x: int| 0 <= x < n && out0[x] == r;
                    assert(out@[x] == out0[x]);
                } else {
                    let y = choose|y: int| t <= y < m && rows@[y] == r;
                    if y == t {
                        assert(hit);
                        assert(out@[n as int] == r);
                    }
                }
            }
            assert forall|x: int| 0 <= x < nn implies part_q(sv, ps, #[trigger] out@[x] as int) by {
                if !(hit && x == n) { assert(out@[x] == out0[x]); }
            }
            assert forall|x: int| 0 <= x < nn implies (#[trigger] oout@[x]) < n_o(sv) && o_key(sv)[oout@[x] as int] == l_okey(sv)[out@[x] as int]
                && ord_q(sv, ps, oout@[x] as int) by {
                if !(hit && x == n) { assert(out@[x] == out0[x] && oout@[x] == oout0[x]); }
            }
        }
        if hit {
            n = n + 1;
        }
        t = t + 1;
    }
    proof {
        assert forall|r: int| b <= r < e && #[trigger] line_q(sv, ps, r) implies exists|x: int| 0 <= x < n && out@[x] == r by {}
    }
    n
}

/// The totals of the lineitem rows `lo..hi`, order first, block by block (`N`-entry row buffers).
pub fn scan_range_o<const N: usize>(c: &Cols, d: &Dir, lo: usize, hi: usize,
    b3: &mut [usize; N], b4: &mut [usize; N], b5: &mut [usize; N], b6: &mut [usize; N],
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Option<Acc>)
    requires scan_ok(*c, *d, sv, ps), lo <= hi <= c.nl, N > 0,
    ensures
        r matches Some(acc) ==> acc_ok(acc, sv, ps, lo as int, hi as int),
        (*d.oix).mode != GUESS ==> r is Some,
    no_unwind
{
    let mut acc = acc_zero(Ghost(sv), Ghost(ps), Ghost(lo as int));
    let mut cur = Cur { ok: false, j: 0, k: 0, q: false };
    let mut b = lo;
    while b < hi
        invariant
            scan_ok(*c, *d, sv, ps), lo <= b <= hi <= c.nl, N > 0, cur_ok(cur, sv, ps),
            b3@.len() == N, b4@.len() == N, b5@.len() == N, b6@.len() == N,
            acc_ok(acc, sv, ps, lo as int, b as int),
        decreases hi - b,
    {
        let e = if hi - b > N { b + N } else { hi };
        let (m, cur2, ok) = stage_o(c, d, b, e, b3, b4, cur, Ghost(sv), Ghost(ps));
        if !ok {
            return None;
        }
        cur = cur2;
        let n = part_o(c, d, b3, b4, m, b, e, b5, b6, Ghost(sv), Ghost(ps));
        proof {
            assert(ords_ok(sv, b5@, b6@, n as int));
            assert(ords_qual(sv, ps, b6@, n as int)) by {
                assert forall|x: int| 0 <= x < n implies ckey_in(sv, ps, o_cust(sv)[#[trigger] b6@[x] as int] as int) by {
                    assert(ord_q(sv, ps, b6@[x] as int));
                }
            }
        }
        acc = stage3(c, d, b5, b6, n, b, e, acc, true, Ghost(sv), Ghost(ps), Ghost(lo as int));
        b = e;
    }
    Some(acc)
}

/// An estimate of the lineitem rows whose order is selected: `samples` evenly spaced rows, scaled to all rows (a hint
/// for choosing a plan; proves nothing; a probe that misses counts as not selected), and whether a search missed (every
/// lineitem's order exists, so a miss means that the index's guess of sorted keys is wrong).
pub fn sampled_ord_hits(c: &Cols, oix: &KeyIndex, cs: &CSet, samples: usize, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: (usize, bool))
    requires cols_ok(*c, sv), keys_ok(sv), index_ok(*oix), (*oix).keys@ == o_key(sv), (*oix).n == n_o(sv), cset_ok(*cs, sv, ps),
{
    if c.nl == 0 || samples == 0 {
        return (0, false);
    }
    let stride = if c.nl / samples > 1 { c.nl / samples } else { 1 };
    let mut hits: usize = 0;
    let mut seen: usize = 0;
    let mut miss = false;
    let mut r: usize = 0;
    // each sample's search starts from the previous sample's order (a short gallop when the lineitems run in order)
    let mut from: usize = c.no;
    while r < c.nl
        invariant cols_ok(*c, sv), keys_ok(sv), index_ok(*oix), (*oix).keys@ == o_key(sv), (*oix).n == n_o(sv),
            cset_ok(*cs, sv, ps), stride >= 1, hits <= seen,
        decreases c.nl - r,
    {
        // a `RANGE` index answers without the gallop (its keys are not in order)
        let found = if oix.mode == RANGE { lookup(oix, c.l_ok[r]) } else { seek(oix, c.l_ok[r], from) };
        match found {
            Some(j) => {
                from = j;
                let dt = c.o_date[j];
                if 9131 <= dt && dt <= 9861 && cset_has(cs, c.o_cust[j], Ghost(sv), Ghost(ps)) && hits < usize::MAX {
                    hits = hits + 1;
                }
            },
            None => {
                // a guessed index that misses is dropped: no estimate is needed from it
                if oix.mode == GUESS {
                    return (0, true);
                }
                miss = true;
            },
        }
        if seen < usize::MAX { seen = seen + 1; }
        if hits > seen { hits = seen; }
        r = if c.nl - r > stride { r + stride } else { c.nl };
    }
    if seen == 0 {
        return (0, miss);
    }
    proof {
        assert((hits as u128) * (c.nl as u128) <= 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128) by (nonlinear_arith)
            requires hits <= 0xffff_ffff_ffff_ffffu128, c.nl <= 0xffff_ffff_ffff_ffffu128;
    }
    let scaled = (hits as u128) * (c.nl as u128) / (seen as u128);
    (if scaled > usize::MAX as u128 { usize::MAX } else { scaled as usize }, miss)
}

} // verus!
