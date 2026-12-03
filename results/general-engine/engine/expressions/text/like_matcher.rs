//! A `no_unwind`, allocation-free LIKE matcher over a byte range `s[lo .. hi]` of a slice (usable in worker task
//! bodies), proved equal to `like_and_substring::like_truth` on ASCII ranges.
//!
//! The same greedy segment matcher as `like_and_substring` (the pattern split at `%`: the first segment anchored at the
//! start, the last at the end, every middle segment at its leftmost occurrence), but reading the text through
//! offsets `lo + k` instead of a subslice, and the pattern straight from its `Vec`. The middle-segment search
//! tests the segment's first literal byte before a full comparison. Its proof lemmas are `like_and_substring`'s.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::chars::*;
use crate::spec::fns::like::*;
use crate::bridge::fns::like::{no_dangling, lemma_like_mt_std};
use crate::agent::expressions::text::like_and_substring::{
    byte_chars, BTok, btok_view, esc_view, ptoks, ls, lsf, seg_len, seg_rest, seg_ok, lemma_seq1_eq, lemma_ls_step,
    lemma_seg_split, lemma_any_from, lemma_lsf_empty, lemma_lsf_any, lemma_lsf_last, lemma_lsf_leftmost, lemma_lsf_none
};

verus! {

// ---------------------------------------------------------------------------------------------------------
// The text of a range, and the pattern tokens.
// ---------------------------------------------------------------------------------------------------------

pub open spec fn range_chars(s: Seq<u8>, lo: int, hi: int) -> Seq<Seq<u8>> {
    byte_chars(s.subrange(lo, hi))
}

/// The token starting at byte `q` of the pattern and the byte position after it.
fn tok_at(p: &Vec<u8>, e: Option<u8>, q: usize) -> (r: (BTok, usize))
    requires q < p@.len(),
    ensures
        q < r.1 <= p@.len(),
        r.0 is Any ==> r.1 == q + 1,
        ptoks(p@, e, q as int) == seq![btok_view(r.0)] + ptoks(p@, e, r.1 as int),
    no_unwind
{
    let ghost pc = byte_chars(p@);
    let ghost ev = esc_view(e);
    let pl = p.len();
    let x = p[q];
    assert(pc[q as int] == seq![x]);
    let is_esc = match e {
        Some(c) => c == x,
        None => false,
    };
    proof {
        match e {
            Some(c) => lemma_seq1_eq(c, x),
            None => {},
        }
    }
    assert(is_esc == (ev == Some(pc[q as int])));
    if is_esc {
        if q + 1 >= pl {
            proof {
                assert(ptoks(p@, e, p@.len() as int) =~= Seq::<LikeTok>::empty());
                assert(ptoks(p@, e, q as int) =~= seq![LikeTok::Dangling] + ptoks(p@, e, p@.len() as int));
            }
            (BTok::Dangling, pl)
        } else {
            let y = p[q + 1];
            assert(pc[q + 1] == seq![y]);
            (BTok::Lit(y), q + 2)
        }
    } else {
        proof {
            lemma_seq1_eq(x, 0x25u8);
            lemma_seq1_eq(x, 0x5Fu8);
        }
        if x == 0x25u8 {
            (BTok::Any, q + 1)
        } else if x == 0x5Fu8 {
            (BTok::One, q + 1)
        } else {
            (BTok::Lit(x), q + 1)
        }
    }
}

// ---------------------------------------------------------------------------------------------------------
// The matcher on `s[lo .. hi]`: text positions `k` are relative to `lo`.
// ---------------------------------------------------------------------------------------------------------

fn seg_match_at(s: &[u8], lo: usize, hi: usize, p: &Vec<u8>, e: Option<u8>, q: usize, k: usize) -> (r: bool)
    requires
        lo <= hi <= s@.len(),
        q <= p@.len(),
        k <= hi - lo,
    ensures r == seg_ok(range_chars(s@, lo as int, hi as int), ptoks(p@, e, q as int), k as int),
    no_unwind
{
    let ghost t = range_chars(s@, lo as int, hi as int);
    let n = hi - lo;
    let pl = p.len();
    let mut qq = q;
    let mut kk = k;
    loop
        invariant
            q <= qq <= pl,
            pl == p@.len(),
            lo <= hi <= s@.len(),
            n == hi - lo,
            k <= kk <= n,
            t == range_chars(s@, lo as int, hi as int),
            t.len() == n,
            seg_ok(t, ptoks(p@, e, qq as int), kk as int) == seg_ok(t, ptoks(p@, e, q as int), k as int),
        decreases pl - qq,
    {
        if qq >= pl {
            return true;
        }
        let (tk, nx) = tok_at(p, e, qq);
        let ghost cur = ptoks(p@, e, qq as int);
        proof {
            assert(cur[0] == btok_view(tk));
            assert(cur.drop_first() =~= ptoks(p@, e, nx as int));
        }
        match tk {
            BTok::Any => {
                return true;
            },
            BTok::Dangling => {
                return false;
            },
            BTok::Lit(c) => {
                if kk < n && s[lo + kk] == c {
                    proof {
                        assert(t[kk as int] == seq![s@[lo + kk]]);
                        lemma_seq1_eq(s@[lo + kk], c);
                    }
                    kk = kk + 1;
                    qq = nx;
                } else {
                    proof {
                        if kk < n {
                            assert(t[kk as int] == seq![s@[lo + kk]]);
                            lemma_seq1_eq(s@[lo + kk], c);
                        }
                    }
                    return false;
                }
            },
            BTok::One => {
                if kk < n {
                    kk = kk + 1;
                    qq = nx;
                } else {
                    return false;
                }
            },
        }
    }
}

/// The segment at byte `q`: its number of tokens and the byte position after it (the end, or a `%`).
fn seg_info(p: &Vec<u8>, e: Option<u8>, q: usize) -> (r: (usize, usize))
    requires q <= p@.len(),
    ensures
        q <= r.1 <= p@.len(),
        r.0 <= r.1 - q,
        r.0 as int == seg_len(ptoks(p@, e, q as int)),
        seg_rest(ptoks(p@, e, q as int)) == ptoks(p@, e, r.1 as int),
        r.1 < p@.len() ==> ptoks(p@, e, r.1 as int) == seq![LikeTok::Any] + ptoks(p@, e, r.1 + 1),
    no_unwind
{
    let pl = p.len();
    let mut qq = q;
    let mut m: usize = 0;
    loop
        invariant
            q <= qq <= pl,
            pl == p@.len(),
            m <= qq - q,
            m + seg_len(ptoks(p@, e, qq as int)) == seg_len(ptoks(p@, e, q as int)),
            seg_rest(ptoks(p@, e, qq as int)) == seg_rest(ptoks(p@, e, q as int)),
        decreases pl - qq,
    {
        if qq >= pl {
            return (m, qq);
        }
        let (tk, nx) = tok_at(p, e, qq);
        let ghost cur = ptoks(p@, e, qq as int);
        proof {
            assert(cur[0] == btok_view(tk));
            assert(cur.drop_first() =~= ptoks(p@, e, nx as int));
        }
        match tk {
            BTok::Any => {
                return (m, qq);
            },
            _ => {
                m = m + 1;
                qq = nx;
            },
        }
    }
}

/// The first byte of the segment at `q` when its first token is a literal (`None`: no such filter).
fn first_lit(p: &Vec<u8>, e: Option<u8>, q: usize) -> (r: Option<u8>)
    requires q <= p@.len(),
    ensures
        r matches Some(c) ==> ptoks(p@, e, q as int).len() > 0 && ptoks(p@, e, q as int)[0] == LikeTok::Lit(seq![c]),
    no_unwind
{
    if q >= p.len() {
        return None;
    }
    let (tk, _nx) = tok_at(p, e, q);
    match tk {
        BTok::Lit(c) => Some(c),
        _ => None,
    }
}

fn find_seg(s: &[u8], lo: usize, hi: usize, p: &Vec<u8>, e: Option<u8>, q: usize, m: usize, i: usize) -> (r: Option<usize>)
    requires
        lo <= hi <= s@.len(),
        q <= p@.len(),
        i <= hi - lo,
        m as int == seg_len(ptoks(p@, e, q as int)),
    ensures
        match r {
            Some(k) => i <= k && k + m <= hi - lo
                && seg_ok(range_chars(s@, lo as int, hi as int), ptoks(p@, e, q as int), k as int)
                && forall|kk: int| i <= kk < k ==> !#[trigger] seg_ok(range_chars(s@, lo as int, hi as int), ptoks(p@, e, q as int), kk),
            None => forall|kk: int| i <= kk && kk + m <= hi - lo
                ==> !#[trigger] seg_ok(range_chars(s@, lo as int, hi as int), ptoks(p@, e, q as int), kk),
        },
    no_unwind
{
    let ghost t = range_chars(s@, lo as int, hi as int);
    let ghost pq = ptoks(p@, e, q as int);
    let n = hi - lo;
    if m > n {
        return None;
    }
    let first = first_lit(p, e, q);
    proof {
        if first is Some {
            assert(seg_len(pq) == 1 + seg_len(pq.drop_first()));
        }
    }
    let last = n - m;
    let mut k = i;
    while k <= last
        invariant
            i <= k,
            last + m == n,
            n == hi - lo,
            lo <= hi <= s@.len(),
            q <= p@.len(),
            t == range_chars(s@, lo as int, hi as int),
            t.len() == n,
            pq == ptoks(p@, e, q as int),
            first matches Some(c) ==> pq.len() > 0 && pq[0] == LikeTok::Lit(seq![c]),
            first is Some ==> m >= 1,
            forall|kk: int| i <= kk < k ==> !#[trigger] seg_ok(t, pq, kk),
        decreases last + 1 - k,
    {
        // A cheap test of the first literal byte before the full comparison.
        let cand = match first {
            Some(c) => s[lo + k] == c,
            None => true,
        };
        if cand && seg_match_at(s, lo, hi, p, e, q, k) {
            return Some(k);
        }
        proof {
            if !cand {
                let c = first->Some_0;
                assert(t[k as int] == seq![s@[lo + k]]);
                lemma_seq1_eq(s@[lo + k], c);
                assert(!seg_ok(t, pq, k as int));
            }
        }
        if k == last {
            return None;
        }
        k = k + 1;
    }
    None
}

pub fn like_core(s: &[u8], lo: usize, hi: usize, p: &Vec<u8>, e: Option<u8>) -> (r: bool)
    requires lo <= hi <= s@.len(),
    ensures r == ls(range_chars(s@, lo as int, hi as int), ptoks(p@, e, 0), 0),
    no_unwind
{
    let ghost t = range_chars(s@, lo as int, hi as int);
    let n = hi - lo;
    let pl = p.len();
    // The first segment, anchored at the start.
    let (m0, q0) = seg_info(p, e, 0);
    proof {
        assert(t.len() == n);
        lemma_seg_split(t, ptoks(p@, e, 0), 0);
    }
    if !seg_match_at(s, lo, hi, p, e, 0, 0) {
        return false;
    }
    if q0 >= pl {
        proof {
            lemma_ls_step(t, ptoks(p@, e, q0 as int), m0 as int);
        }
        return m0 == n;
    }
    proof {
        let r0 = ptoks(p@, e, q0 as int);
        lemma_any_from(t, r0, m0 as int);
        assert(r0.drop_first() =~= ptoks(p@, e, q0 + 1));
    }
    let mut i = m0;
    let mut q = q0 + 1;
    loop
        invariant
            i <= n,
            q <= pl,
            n == hi - lo,
            lo <= hi <= s@.len(),
            pl == p@.len(),
            t == range_chars(s@, lo as int, hi as int),
            t.len() == n,
            lsf(t, ptoks(p@, e, q as int), i as int) == ls(t, ptoks(p@, e, 0), 0),
        decreases pl - q,
    {
        let ghost cur = ptoks(p@, e, q as int);
        if q >= pl {
            proof {
                assert(cur =~= Seq::<LikeTok>::empty());
                lemma_lsf_empty(t, cur, i as int);
            }
            return true;
        }
        let (tk, nx) = tok_at(p, e, q);
        let is_any = match tk {
            BTok::Any => true,
            _ => false,
        };
        if is_any {
            proof {
                lemma_lsf_any(t, cur, i as int);
                assert(cur.drop_first() =~= ptoks(p@, e, nx as int));
            }
            q = nx;
        } else {
            let (m, qe) = seg_info(p, e, q);
            if qe >= pl {
                // The last segment, anchored at the end.
                proof {
                    assert(ptoks(p@, e, qe as int) =~= Seq::<LikeTok>::empty());
                    lemma_lsf_last(t, cur, i as int);
                }
                if m > n - i {
                    return false;
                }
                return seg_match_at(s, lo, hi, p, e, q, n - m);
            }
            // A middle segment: its leftmost occurrence.
            match find_seg(s, lo, hi, p, e, q, m, i) {
                None => {
                    proof {
                        lemma_lsf_none(t, cur, i as int);
                    }
                    return false;
                },
                Some(k) => {
                    proof {
                        lemma_lsf_leftmost(t, cur, i as int, k as int);
                        assert(seg_rest(cur).drop_first() =~= ptoks(p@, e, qe + 1));
                    }
                    i = k + m;
                    q = qe + 1;
                },
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------
// The entry point.
// ---------------------------------------------------------------------------------------------------------

} // verus!
