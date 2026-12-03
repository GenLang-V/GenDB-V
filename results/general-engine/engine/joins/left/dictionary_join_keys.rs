//! Composite join keys over sorted text dictionaries (`base_tables::TCol::Dk`) as one exact integer per row. The build
//! side's codes are kept; the probing side's codes are translated into the build side's (`dictionary_translation::dk_map`; a NULL or
//! an entry the build side lacks has no translation). The components are packed in mixed radix (radix of key `k`:
//! the build side's entry count), so two rows' packed codes are equal exactly when every component is: the code of
//! a row with a NULL key, or (probing side) a key value the build side never holds, is `NO_CODE`, which no build row
//! has. `lemma_dk_key`: one key's text equality `=` is `True` exactly when the translated codes agree.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::NULL_ID;
use crate::agent::storage_access::dictionary_translation::*;
use crate::agent::joins::left::left_join::NO_CODE;
use crate::bridge::equality::lemma_lex_cmp_zero;

verus! {

/// One key of the probing side: its codes, their translation into the build side's codes, the build side's entry
/// count.
pub struct PKey {
    pub codes: Codes,
    pub map: Vec<u32>,
    pub radix: u64,
}

/// One key of the build side: its codes and entry count (the code `radix` is NULL).
pub struct BKey {
    pub codes: Codes,
    pub radix: u64,
}

pub open spec fn prod_p(ks: Seq<PKey>, k: int) -> int
    decreases k,
{
    if k <= 0 { 1 } else { prod_p(ks, k - 1) * ks[k - 1].radix }
}

/// Component `k` of probing row `id`: its translated code (`NO_ENTRY`: none).
pub open spec fn pcomp(ks: Seq<PKey>, k: int, id: int) -> u32 {
    ks[k].map@[codes_at(ks[k].codes, id)]
}

/// Component `k` of build row `j`: its code (`radix`: NULL).
pub open spec fn bcomp(ks: Seq<BKey>, k: int, j: int) -> int {
    codes_at(ks[k].codes, j)
}

/// The packed components `0 .. k` of probing row `id` (`None`: one has no translation).
pub open spec fn ppack(ks: Seq<PKey>, id: int, k: int) -> Option<int>
    decreases k,
{
    if k <= 0 {
        Some(0int)
    } else {
        match ppack(ks, id, k - 1) {
            None => None,
            Some(a) => if pcomp(ks, k - 1, id) == NO_ENTRY { None } else { Some(a * ks[k - 1].radix + pcomp(ks, k - 1, id)) },
        }
    }
}

/// The packed components `0 .. k` of build row `j` (`None`: one is NULL).
pub open spec fn bpack(ks: Seq<BKey>, j: int, k: int) -> Option<int>
    decreases k,
{
    if k <= 0 {
        Some(0int)
    } else {
        match bpack(ks, j, k - 1) {
            None => None,
            Some(a) => if bcomp(ks, k - 1, j) == ks[k - 1].radix { None } else { Some(a * ks[k - 1].radix + bcomp(ks, k - 1, j)) },
        }
    }
}

/// The code of probing row `id` (`NULL_ID`: a NULL-padded row).
pub open spec fn pcode(ks: Seq<PKey>, id: u32) -> u64 {
    if id == NULL_ID {
        NO_CODE
    } else {
        match ppack(ks, id as int, ks.len() as int) {
            Some(a) => a as u64,
            None => NO_CODE,
        }
    }
}

pub open spec fn bcode(ks: Seq<BKey>, j: int) -> u64 {
    match bpack(ks, j, ks.len() as int) {
        Some(a) => a as u64,
        None => NO_CODE,
    }
}

pub open spec fn pkeys_wf(ks: Seq<PKey>, n: int) -> bool {
    &&& forall|k: int| 0 <= k < ks.len() ==> codes_len((#[trigger] ks[k]).codes) == n && ks[k].radix >= 1
    &&& forall|k: int, i: int| 0 <= k < ks.len() && 0 <= i < n ==> #[trigger] codes_at(ks[k].codes, i) < ks[k].map@.len()
    &&& forall|k: int, d: int| 0 <= k < ks.len() && 0 <= d < ks[k].map@.len() ==>
        #[trigger] ks[k].map@[d] == NO_ENTRY || (ks[k].map@[d] as int) < ks[k].radix
    &&& prod_p(ks, ks.len() as int) <= 0x8000_0000_0000_0000
}

/// The build keys over a table of `n` rows: codes up to the radix (the radix itself is NULL).
pub open spec fn bkeys_wf(ks: Seq<BKey>, n: int) -> bool {
    &&& forall|k: int| 0 <= k < ks.len() ==> codes_len((#[trigger] ks[k]).codes) == n
    &&& forall|k: int, j: int| 0 <= k < ks.len() && 0 <= j < n ==> #[trigger] codes_at(ks[k].codes, j) <= ks[k].radix
}

pub open spec fn keys_agree(p: Seq<PKey>, b: Seq<BKey>) -> bool {
    &&& p.len() == b.len()
    &&& forall|k: int| 0 <= k < p.len() ==> (#[trigger] p[k]).radix == b[k].radix
}

pub open spec fn comps_match(p: Seq<PKey>, b: Seq<BKey>, id: int, j: int, k: int) -> bool {
    forall|q: int| 0 <= q < k ==> #[trigger] pcomp(p, q, id) != NO_ENTRY && pcomp(p, q, id) as int == bcomp(b, q, j)
}

pub proof fn lemma_prod_mono(ks: Seq<PKey>, n: int, k: int, m: int)
    requires
        pkeys_wf(ks, n),
        0 <= k <= m <= ks.len(),
    ensures
        1 <= prod_p(ks, k) <= prod_p(ks, m),
    decreases m - k,
{
    if k < m {
        lemma_prod_mono(ks, n, k, m - 1);
        let a = prod_p(ks, m - 1);
        let r = ks[m - 1].radix as int;
        assert(r >= 1);
        assert(a <= a * r) by (nonlinear_arith) requires a >= 1, r >= 1;
    } else {
        lemma_prod_pos(ks, n, k);
    }
}

pub proof fn lemma_prod_pos(ks: Seq<PKey>, n: int, k: int)
    requires
        pkeys_wf(ks, n),
        0 <= k <= ks.len(),
    ensures
        1 <= prod_p(ks, k),
    decreases k,
{
    if k > 0 {
        lemma_prod_pos(ks, n, k - 1);
        let a = prod_p(ks, k - 1);
        let r = ks[k - 1].radix as int;
        assert(r >= 1);
        assert(1 <= a * r) by (nonlinear_arith) requires a >= 1, r >= 1;
    }
}

/// Mixed radix is injective on digits below the radix.
pub proof fn lemma_mixed(a: int, e: int, b: int, f: int, n: int)
    requires
        0 <= a,
        0 <= b,
        0 <= e < n,
        0 <= f < n,
        a * n + e == b * n + f,
    ensures
        a == b,
        e == f,
{
    if a < b {
        assert(a * n + e < b * n + f) by (nonlinear_arith) requires a < b, 0 <= e < n, 0 <= f;
    } else if a > b {
        assert(a * n + e > b * n + f) by (nonlinear_arith) requires a > b, 0 <= f < n, 0 <= e;
    }
}

pub proof fn lemma_mixed_bound(a: int, e: int, p: int, n: int)
    requires
        0 <= a < p,
        0 <= e < n,
    ensures
        0 <= a * n + e < p * n,
{
    assert(0 <= a * n + e < p * n) by (nonlinear_arith) requires 0 <= a < p, 0 <= e < n;
}

pub proof fn lemma_ppack_bound(ks: Seq<PKey>, n: int, id: int, k: int)
    requires
        pkeys_wf(ks, n),
        0 <= id < n,
        0 <= k <= ks.len(),
    ensures
        ppack(ks, id, k) matches Some(a) ==> 0 <= a < prod_p(ks, k),
    decreases k,
{
    if k > 0 {
        lemma_ppack_bound(ks, n, id, k - 1);
        match ppack(ks, id, k - 1) {
            Some(a) => {
                let e = pcomp(ks, k - 1, id);
                if e != NO_ENTRY {
                    assert(codes_at(ks[k - 1].codes, id) < ks[k - 1].map@.len());
                    assert((e as int) < ks[k - 1].radix);
                    lemma_mixed_bound(a, e as int, prod_p(ks, k - 1), ks[k - 1].radix as int);
                }
            },
            None => {},
        }
    }
}

pub proof fn lemma_bpack_bound(p: Seq<PKey>, b: Seq<BKey>, np: int, n: int, j: int, k: int)
    requires
        pkeys_wf(p, np),
        bkeys_wf(b, n),
        keys_agree(p, b),
        0 <= j < n,
        0 <= k <= b.len(),
    ensures
        bpack(b, j, k) matches Some(a) ==> 0 <= a < prod_p(p, k),
    decreases k,
{
    if k > 0 {
        lemma_bpack_bound(p, b, np, n, j, k - 1);
        match bpack(b, j, k - 1) {
            Some(a) => {
                let e = bcomp(b, k - 1, j);
                if e != b[k - 1].radix {
                    assert(0 <= codes_at(b[k - 1].codes, j) <= b[k - 1].radix);
                    assert(p[k - 1].radix == b[k - 1].radix);
                    lemma_mixed_bound(a, e, prod_p(p, k - 1), p[k - 1].radix as int);
                }
            },
            None => {},
        }
    }
}

pub proof fn lemma_pack_match(p: Seq<PKey>, b: Seq<BKey>, np: int, n: int, id: int, j: int, k: int)
    requires
        pkeys_wf(p, np),
        bkeys_wf(b, n),
        keys_agree(p, b),
        0 <= id < np,
        0 <= j < n,
        0 <= k <= p.len(),
    ensures
        (ppack(p, id, k) is Some && ppack(p, id, k) == bpack(b, j, k)) == comps_match(p, b, id, j, k),
    decreases k,
{
    if k > 0 {
        lemma_pack_match(p, b, np, n, id, j, k - 1);
        lemma_ppack_bound(p, np, id, k - 1);
        lemma_bpack_bound(p, b, np, n, j, k - 1);
        let e = pcomp(p, k - 1, id);
        let f = bcomp(b, k - 1, j);
        let r = p[k - 1].radix as int;
        assert(r == b[k - 1].radix);
        assert(codes_at(p[k - 1].codes, id) < p[k - 1].map@.len());
        assert(e == NO_ENTRY || (e as int) < r);
        assert(0 <= codes_at(b[k - 1].codes, j) <= b[k - 1].radix);
        if ppack(p, id, k) is Some && ppack(p, id, k) == bpack(b, j, k) {
            let a = ppack(p, id, k - 1)->Some_0;
            let c = bpack(b, j, k - 1)->Some_0;
            assert(e != NO_ENTRY);
            assert(f != r);
            lemma_mixed(a, e as int, c, f, r);
            assert(comps_match(p, b, id, j, k - 1));
            assert forall|q: int| 0 <= q < k implies #[trigger] pcomp(p, q, id) != NO_ENTRY && pcomp(p, q, id) as int == bcomp(b, q, j) by {
                if q < k - 1 {
                    assert(comps_match(p, b, id, j, k - 1));
                }
            }
        }
        if comps_match(p, b, id, j, k) {
            assert forall|q: int| 0 <= q < k - 1 implies #[trigger] pcomp(p, q, id) != NO_ENTRY && pcomp(p, q, id) as int == bcomp(b, q, j) by {
                assert(comps_match(p, b, id, j, k));
            }
            assert(comps_match(p, b, id, j, k - 1));
            assert(pcomp(p, k - 1, id) != NO_ENTRY && pcomp(p, k - 1, id) as int == bcomp(b, k - 1, j));
        }
    }
}

pub proof fn lemma_code_match(p: Seq<PKey>, b: Seq<BKey>, np: int, n: int, id: u32, j: int)
    requires
        pkeys_wf(p, np),
        bkeys_wf(b, n),
        keys_agree(p, b),
        id == NULL_ID || (id as int) < np,
        np < NULL_ID,
        0 <= j < n,
    ensures
        (pcode(p, id) != NO_CODE && pcode(p, id) == bcode(b, j)) == (id != NULL_ID && comps_match(p, b, id as int, j, p.len() as int)),
{
    let kk = p.len() as int;
    lemma_prod_mono(p, np, kk, kk);
    lemma_bpack_bound(p, b, np, n, j, kk);
    if id != NULL_ID {
        lemma_pack_match(p, b, np, n, id as int, j, kk);
        lemma_ppack_bound(p, np, id as int, kk);
    }
}

pub proof fn lemma_ppack_none(ks: Seq<PKey>, id: int, k: int, m: int)
    requires
        0 <= k <= m,
        ppack(ks, id, k) is None,
    ensures
        ppack(ks, id, m) is None,
    decreases m - k,
{
    if k < m {
        lemma_ppack_none(ks, id, k, m - 1);
    }
}

pub proof fn lemma_bpack_none(ks: Seq<BKey>, j: int, k: int, m: int)
    requires
        0 <= k <= m,
        bpack(ks, j, k) is None,
    ensures
        bpack(ks, j, m) is None,
    decreases m - k,
{
    if k < m {
        lemma_bpack_none(ks, j, k, m - 1);
    }
}

pub fn pcode_exec(ks: &Vec<PKey>, id: u32, Ghost(n): Ghost<int>) -> (r: u64)
    requires
        pkeys_wf(ks@, n),
        id == NULL_ID || (id as int) < n,
    ensures
        r == pcode(ks@, id),
    no_unwind
{
    if id == NULL_ID {
        return NO_CODE;
    }
    let nk = ks.len();
    proof {
        lemma_prod_mono(ks@, n, nk as int, nk as int);
    }
    let mut a: u64 = 0;
    let mut k: usize = 0;
    while k < nk
        invariant
            pkeys_wf(ks@, n),
            0 <= id < n,
            nk == ks@.len(),
            k <= nk,
            ppack(ks@, id as int, k as int) == Some(a as int),
        decreases nk - k,
    {
        let key = &ks[k];
        proof {
            assert(codes_len(ks@[k as int].codes) == n);
        }
        let c = codes_get(&key.codes, id as usize);
        proof {
            assert(codes_at(ks@[k as int].codes, id as int) < ks@[k as int].map@.len());
        }
        let ml = key.map.len();
        proof {
            assert((c as int) < ml as int);
        }
        let ci = c as usize;
        let e = key.map[ci];
        proof {
            assert(e == pcomp(ks@, k as int, id as int));
        }
        if e == NO_ENTRY {
            proof {
                lemma_ppack_none(ks@, id as int, k + 1, nk as int);
            }
            return NO_CODE;
        }
        proof {
            assert((e as int) < ks@[k as int].radix);
            lemma_ppack_bound(ks@, n, id as int, k as int);
            lemma_prod_mono(ks@, n, k + 1, nk as int);
            lemma_mixed_bound(a as int, e as int, prod_p(ks@, k as int), key.radix as int);
        }
        a = a * key.radix + e as u64;
        k = k + 1;
    }
    proof {
        lemma_ppack_bound(ks@, n, id as int, nk as int);
    }
    a
}

pub fn bcode_exec(ks: &Vec<BKey>, j: usize, Ghost(p): Ghost<Seq<PKey>>, Ghost(np): Ghost<int>, Ghost(n): Ghost<int>) -> (r: u64)
    requires
        pkeys_wf(p, np),
        bkeys_wf(ks@, n),
        keys_agree(p, ks@),
        j < n,
    ensures
        r == bcode(ks@, j as int),
    no_unwind
{
    let nk = ks.len();
    proof {
        lemma_prod_mono(p, np, nk as int, nk as int);
    }
    let mut a: u64 = 0;
    let mut k: usize = 0;
    while k < nk
        invariant
            pkeys_wf(p, np),
            bkeys_wf(ks@, n),
            keys_agree(p, ks@),
            j < n,
            nk == ks@.len(),
            k <= nk,
            bpack(ks@, j as int, k as int) == Some(a as int),
        decreases nk - k,
    {
        let key = &ks[k];
        proof {
            assert(codes_len(ks@[k as int].codes) == n);
        }
        let c = codes_get(&key.codes, j);
        if c == key.radix {
            proof {
                lemma_bpack_none(ks@, j as int, k + 1, nk as int);
            }
            return NO_CODE;
        }
        proof {
            assert(0 <= codes_at(ks@[k as int].codes, j as int) <= ks@[k as int].radix);
            assert(p[k as int].radix == ks@[k as int].radix);
            lemma_bpack_bound(p, ks@, np, n, j as int, k as int);
            lemma_prod_mono(p, np, k + 1, nk as int);
            lemma_mixed_bound(a as int, c as int, prod_p(p, k as int), key.radix as int);
        }
        a = a * key.radix + c;
        k = k + 1;
    }
    proof {
        lemma_bpack_bound(p, ks@, np, n, j as int, nk as int);
    }
    a
}

// ------------------------------------------------------------------------------------------- one key's text equality

pub proof fn lemma_dk_key(lc: Codes, lo: Seq<u64>, lb: Seq<u8>, nl: int, rc: Codes, ro: Seq<u64>, rb: Seq<u8>, nr: int,
    m: Seq<u32>, id: int, j: int)
    requires
        dk_wf(lc, lo, lb, nl),
        dk_wf(rc, ro, rb, nr),
        dmap_ok(m, lo, lb, ro, rb),
        0 <= id < nl,
        0 <= j < nr,
    ensures ({
        let u = dk_value(lc, lo, lb, id);
        let v = dk_value(rc, ro, rb, j);
        let e = m[codes_at(lc, id)];
        &&& 0 <= codes_at(lc, id) < m.len()
        &&& 0 <= codes_at(rc, j) <= ro.len() - 1
        &&& cmp_truth(CmpOp::Eq, u, v) is Ok
        &&& cmp_truth(CmpOp::Eq, v, u) == cmp_truth(CmpOp::Eq, u, v)
        &&& (cmp_truth(CmpOp::Eq, u, v) == Ok::<Truth, SqlError>(Truth::True))
            == (e != NO_ENTRY && e as int == codes_at(rc, j))
        &&& (e as int == ro.len() - 1 ==> e == NO_ENTRY)
    }),
{
    lemma_dk_wf(lc, lo, lb, nl);
    lemma_dk_wf(rc, ro, rb, nr);
    lemma_dk_value(lc, lo, lb, id);
    lemma_dk_value(rc, ro, rb, j);
    let cl = codes_at(lc, id);
    let cr = codes_at(rc, j);
    let u = dk_value(lc, lo, lb, id);
    let v = dk_value(rc, ro, rb, j);
    assert(0 <= cl <= lo.len() - 1);
    assert(0 <= cr <= ro.len() - 1) by {
        assert(codes_at(rc, j) <= ro.len() - 1);
        lemma_codes_nonneg(rc, j);
    }
    lemma_codes_nonneg(lc, id);
    let e = m[cl];
    if cl < lo.len() - 1 {
        assert(dmap_one(m[cl], cl, lo, lb, ro, rb));
    }
    if cl == lo.len() - 1 {
        assert(u is Null);
        assert(e == NO_ENTRY);
    } else if cr == ro.len() - 1 {
        assert(v is Null);
        assert(e == NO_ENTRY || (e as int) < ro.len() - 1);
    } else {
        let a = dk_entry(lo, lb, cl);
        let b = dk_entry(ro, rb, cr);
        assert(u == Val::Text(a));
        assert(v == Val::Text(b));
        lemma_lex_cmp_zero(a, b);
        lemma_lex_cmp_zero(b, a);
        if e == NO_ENTRY {
            assert(dk_entry(ro, rb, cr) != a);
        } else {
            assert(dk_entry(ro, rb, e as int) == a);
            lemma_dk_order(ro, rb, e as int, cr);
        }
    }
}

pub proof fn lemma_codes_nonneg(c: Codes, i: int)
    ensures codes_at(c, i) >= 0,
{
}

} // verus!
