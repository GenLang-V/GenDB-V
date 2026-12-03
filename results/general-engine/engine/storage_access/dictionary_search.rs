//! A text against a sorted dictionary (`base_tables::dk_dict_wf`: entries strictly increasing bytewise, `lex_cmp`):
//! binary search for the number of entries below the text and whether the next entry equals it (`dk_find`,
//! `dk_split`), and the code range on which a comparison of an entry with the text holds (`dk_cmp_codes`,
//! `dk_range_ok`): code order is entry order, so every comparison holds on one range of codes or on the complement
//! of one (`<>`).
use vstd::prelude::*;
use crate::spec::text::lex_cmp;
use crate::spec::scalar::{CmpOp, cmp_holds};
use crate::agent::storage_access::base_tables::{dk_entry, dk_dict_wf, lemma_dk_order};
use crate::bridge::order::{lemma_lex_cmp_antisym, lemma_lex_cmp_trans};
use crate::bridge::equality::lemma_lex_cmp_zero;

verus! {

/// The order of entry `e` against the text.
pub open spec fn dk_sign(lb: int, eh: int, e: int) -> int {
    if e < lb { -1 } else if e < eh { 0 } else { 1 }
}

pub open spec fn dk_split(offs: Seq<u64>, bytes: Seq<u8>, c: Seq<u8>, lb: int, eh: int) -> bool {
    &&& 0 <= lb <= eh <= offs.len() - 1
    &&& eh <= lb + 1
    &&& forall|e: int| 0 <= e < offs.len() - 1 ==> #[trigger] lex_cmp(dk_entry(offs, bytes, e), c) == dk_sign(lb, eh, e)
}

/// The comparison `op` of an entry with `c` holds exactly on the codes `[lo, hi)` (on the other codes when `neg`).
pub open spec fn dk_range_ok(offs: Seq<u64>, bytes: Seq<u8>, c: Seq<u8>, op: CmpOp, lo: int, hi: int, neg: bool) -> bool {
    &&& 0 <= lo <= hi <= offs.len() - 1
    &&& forall|e: int| 0 <= e < offs.len() - 1 ==>
            #[trigger] cmp_holds(op, lex_cmp(dk_entry(offs, bytes, e), c)) == ((lo <= e && e < hi) != neg)
}

pub proof fn lemma_lt_le(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires lex_cmp(a, b) < 0, lex_cmp(b, c) <= 0,
    ensures lex_cmp(a, c) < 0,
{
    lemma_lex_cmp_trans(a, b, c);
    lemma_lex_cmp_zero(a, c);
    if lex_cmp(a, c) == 0 {
        lemma_lex_cmp_antisym(b, c);
        lemma_lex_cmp_antisym(a, b);
    }
}

pub proof fn lemma_le_lt(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires lex_cmp(a, b) <= 0, lex_cmp(b, c) < 0,
    ensures lex_cmp(a, c) < 0,
{
    lemma_lex_cmp_trans(a, b, c);
    lemma_lex_cmp_zero(a, c);
    if lex_cmp(a, c) == 0 {
        lemma_lex_cmp_antisym(b, c);
        lemma_lex_cmp_antisym(a, b);
    }
}

pub proof fn lemma_below(offs: Seq<u64>, bytes: Seq<u8>, c: Seq<u8>, m: int)
    requires
        dk_dict_wf(offs, bytes),
        0 <= m < offs.len() - 1,
        lex_cmp(dk_entry(offs, bytes, m), c) < 0,
    ensures
        forall|e: int| 0 <= e <= m ==> #[trigger] lex_cmp(dk_entry(offs, bytes, e), c) < 0,
{
    assert forall|e: int| 0 <= e <= m implies #[trigger] lex_cmp(dk_entry(offs, bytes, e), c) < 0 by {
        if e < m {
            lemma_dk_order(offs, bytes, e, m);
            lemma_lt_le(dk_entry(offs, bytes, e), dk_entry(offs, bytes, m), c);
        }
    }
}

pub proof fn lemma_above(offs: Seq<u64>, bytes: Seq<u8>, c: Seq<u8>, m: int)
    requires
        dk_dict_wf(offs, bytes),
        0 <= m < offs.len() - 1,
        lex_cmp(dk_entry(offs, bytes, m), c) >= 0,
    ensures
        forall|e: int| m <= e < offs.len() - 1 ==> #[trigger] lex_cmp(dk_entry(offs, bytes, e), c) >= 0,
{
    assert forall|e: int| m <= e < offs.len() - 1 implies #[trigger] lex_cmp(dk_entry(offs, bytes, e), c) >= 0 by {
        if e > m {
            let (em, ee) = (dk_entry(offs, bytes, m), dk_entry(offs, bytes, e));
            lemma_dk_order(offs, bytes, m, e);
            lemma_lex_cmp_antisym(em, c);
            lemma_le_lt(c, em, ee);
            lemma_lex_cmp_antisym(ee, c);
        }
    }
}

pub fn entry_cmp(offs: &[u64], bytes: &[u8], d: usize, c: &[u8]) -> (r: i8)
    requires
        dk_dict_wf(offs@, bytes@),
        d + 1 < offs@.len(),
    ensures
        r as int == lex_cmp(dk_entry(offs@, bytes@, d as int), c@),
{
    let _bl = bytes.len();
    proof {
        assert(offs@[d as int] <= offs@[d + 1] <= bytes@.len());
    }
    let lo = offs[d] as usize;
    let hi = offs[d + 1] as usize;
    let ghost a = bytes@.subrange(lo as int, hi as int);
    let na = hi - lo;
    let nc = c.len();
    let mut i: usize = 0;
    proof {
        assert(a == dk_entry(offs@, bytes@, d as int));
        assert(a.subrange(0, na as int) =~= a);
        assert(c@.subrange(0, nc as int) =~= c@);
    }
    while i < na && i < nc
        invariant
            lo <= hi <= bytes@.len(),
            na == hi - lo,
            a == bytes@.subrange(lo as int, hi as int),
            a == dk_entry(offs@, bytes@, d as int),
            a.len() == na,
            nc == c@.len(),
            i <= na,
            i <= nc,
            lex_cmp(a.subrange(i as int, na as int), c@.subrange(i as int, nc as int)) == lex_cmp(a, c@),
        decreases na - i,
    {
        let x = bytes[lo + i];
        let y = c[i];
        let ghost sa = a.subrange(i as int, na as int);
        let ghost sc = c@.subrange(i as int, nc as int);
        assert(sa[0] == x && sc[0] == y);
        if x < y {
            return -1;
        }
        if x > y {
            return 1;
        }
        assert(sa.drop_first() =~= a.subrange(i + 1, na as int));
        assert(sc.drop_first() =~= c@.subrange(i + 1, nc as int));
        i = i + 1;
    }
    let ghost sa = a.subrange(i as int, na as int);
    let ghost sc = c@.subrange(i as int, nc as int);
    if i == na {
        if i == nc {
            assert(sa.len() == 0 && sc.len() == 0);
            0
        } else {
            assert(sa.len() == 0 && sc.len() > 0);
            -1
        }
    } else {
        assert(sa.len() > 0 && sc.len() == 0);
        1
    }
}

/// `(lb, eh)`: the number of entries below `c`, and `lb + 1` when entry `lb` equals `c` (else `lb`).
pub fn dk_find(offs: &[u64], bytes: &[u8], c: &[u8]) -> (r: (usize, usize))
    requires
        dk_dict_wf(offs@, bytes@),
    ensures
        dk_split(offs@, bytes@, c@, r.0 as int, r.1 as int),
{
    let ne = offs.len() - 1;
    let mut lo: usize = 0;
    let mut hi: usize = ne;
    while lo < hi
        invariant
            dk_dict_wf(offs@, bytes@),
            ne == offs@.len() - 1,
            lo <= hi <= ne,
            forall|e: int| 0 <= e < lo ==> #[trigger] lex_cmp(dk_entry(offs@, bytes@, e), c@) < 0,
            forall|e: int| hi <= e < ne ==> #[trigger] lex_cmp(dk_entry(offs@, bytes@, e), c@) >= 0,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let o = entry_cmp(offs, bytes, mid, c);
        if o < 0 {
            proof {
                lemma_below(offs@, bytes@, c@, mid as int);
            }
            lo = mid + 1;
        } else {
            proof {
                lemma_above(offs@, bytes@, c@, mid as int);
            }
            hi = mid;
        }
    }
    let lb = lo;
    let eq = if lb < ne { entry_cmp(offs, bytes, lb, c) == 0 } else { false };
    let eh = if eq { lb + 1 } else { lb };
    proof {
        assert forall|e: int| 0 <= e < offs@.len() - 1 implies
            #[trigger] lex_cmp(dk_entry(offs@, bytes@, e), c@) == dk_sign(lb as int, eh as int, e) by {
            let ee = dk_entry(offs@, bytes@, e);
            lemma_lex_cmp_zero(ee, c@);
            if e >= lb {
                let el = dk_entry(offs@, bytes@, lb as int);
                lemma_lex_cmp_zero(el, c@);
                if e > lb {
                    lemma_dk_order(offs@, bytes@, e, lb as int);
                    if eq {
                        assert(el == c@);
                    } else if lex_cmp(ee, c@) == 0 {
                        assert(ee == c@);
                        lemma_lex_cmp_antisym(ee, el);
                    }
                }
            }
        }
    }
    (lb, eh)
}

pub fn dk_cmp_codes(op: CmpOp, offs: &[u64], bytes: &[u8], c: &[u8]) -> (r: (usize, usize, bool))
    requires
        dk_dict_wf(offs@, bytes@),
    ensures
        dk_range_ok(offs@, bytes@, c@, op, r.0 as int, r.1 as int, r.2),
{
    let ne = offs.len() - 1;
    let (lb, eh) = dk_find(offs, bytes, c);
    let r = match op {
        CmpOp::Eq => (lb, eh, false),
        CmpOp::Ne => (lb, eh, true),
        CmpOp::Lt => (0, lb, false),
        CmpOp::Le => (0, eh, false),
        CmpOp::Gt => (eh, ne, false),
        CmpOp::Ge => (lb, ne, false),
    };
    proof {
        assert forall|e: int| 0 <= e < offs@.len() - 1 implies
            #[trigger] cmp_holds(op, lex_cmp(dk_entry(offs@, bytes@, e), c@)) == ((r.0 <= e && e < r.1) != r.2) by {
            assert(lex_cmp(dk_entry(offs@, bytes@, e), c@) == dk_sign(lb as int, eh as int, e));
        }
    }
    r
}

} // verus!
