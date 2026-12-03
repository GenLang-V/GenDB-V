//! A required literal of a `LIKE` pattern of any shape: a run of literal tokens `r` (each one allowed ASCII byte,
//! `segments::seg_byte_ok`) at tokens `a .. a + |r|` (`run_at`). Matching consumes those tokens on consecutive text
//! characters, each the single byte of `r` (`lemma_run_found`); the characters spell the text (`concat`), so `r`
//! occurs in the row's bytes (`lemma_run_bytes`), whatever its encoding. A row without `r` is decided (`NOT LIKE`
//! true) by the windowed byte scan for the one segment `r` (`filter_ok`, `lemma_filter_row`), and only the rows
//! holding `r` need the matcher on their characters.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::chars::*;
use crate::spec::fns::like::*;
use crate::exec::fns::like::{ETok, view_toks, view_tok};
use crate::bridge::fns::like::{no_dangling, lemma_like_mt_std};
use crate::agent::common::segments::*;
use crate::agent::common::like_text::toks_of;
use crate::agent::common::find::{Prefix, prefix_ok, prefix_of};

verus! {

/// Tokens `a .. a + |r|` of `tk` are the literal bytes of `r`.
pub open spec fn run_at(tk: Seq<LikeTok>, r: Seq<u8>, a: int) -> bool {
    &&& 0 <= a && a + r.len() <= tk.len()
    &&& forall|m: int| 0 <= m < r.len() ==> #[trigger] tk[a + m] == LikeTok::Lit(seq![r[m]])
}

/// The segments `ss` are runs of `tk` in order: segment `k` at tokens `ps[k] ..`, each ending before the next starts.
pub open spec fn runs_at(tk: Seq<LikeTok>, ss: Seq<Seq<u8>>, ps: Seq<int>) -> bool {
    &&& ps.len() == ss.len()
    &&& forall|k: int| 0 <= k < ss.len() ==> #[trigger] run_at(tk, ss[k], ps[k])
    &&& forall|k: int| #![trigger ps[k]] 0 <= k < ss.len() - 1 ==> ps[k] + ss[k].len() <= ps[k + 1]
}

/// The segments `ss` are required literals of `pat`, in order (and its `LIKE` never raises).
pub open spec fn filter_ok(pat: Seq<u8>, ss: Seq<Seq<u8>>) -> bool {
    &&& ss.len() >= 1 && segs_ok(ss)
    &&& no_dangling(toks_of(pat))
    &&& exists|ps: Seq<int>| #[trigger] runs_at(toks_of(pat), ss, ps)
}

/// The byte offset of character `i`: the length of the first `i` characters.
pub open spec fn coff(cs: Seq<Seq<u8>>, i: int) -> int {
    concat(cs.subrange(0, i)).len() as int
}

/// Characters `i .. i + |r|` are the single bytes of `r`.
pub open spec fn run_chars(cs: Seq<Seq<u8>>, r: Seq<u8>, i: int) -> bool {
    &&& 0 <= i && i + r.len() <= cs.len()
    &&& forall|m: int| 0 <= m < r.len() ==> #[trigger] cs[i + m] == seq![r[m]]
}

proof fn lemma_concat_step(cs: Seq<Seq<u8>>, k: int)
    requires 0 <= k < cs.len(),
    ensures concat(cs.subrange(0, k + 1)) == concat(cs.subrange(0, k)) + cs[k],
{
    let s = cs.subrange(0, k + 1);
    assert(s.drop_last() =~= cs.subrange(0, k));
    assert(s.last() == cs[k]);
}

/// The first `k` characters spell a prefix of the text.
proof fn lemma_concat_prefix(cs: Seq<Seq<u8>>, k: int)
    requires 0 <= k <= cs.len(),
    ensures coff(cs, k) <= concat(cs).len(), concat(cs).subrange(0, coff(cs, k)) == concat(cs.subrange(0, k)),
    decreases cs.len() - k,
{
    if k == cs.len() {
        assert(cs.subrange(0, k) =~= cs);
        assert(concat(cs).subrange(0, concat(cs).len() as int) =~= concat(cs));
    } else {
        lemma_concat_prefix(cs, k + 1);
        lemma_concat_step(cs, k);
        let a = concat(cs.subrange(0, k));
        let b = concat(cs.subrange(0, k + 1));
        assert(concat(cs).subrange(0, a.len() as int) =~= b.subrange(0, a.len() as int));
        assert(b.subrange(0, a.len() as int) =~= a);
    }
}

/// Offsets do not decrease.
pub proof fn lemma_coff_mono(cs: Seq<Seq<u8>>, i: int, j: int)
    requires 0 <= i <= j <= cs.len(),
    ensures coff(cs, i) <= coff(cs, j),
    decreases j - i,
{
    if i < j {
        lemma_coff_mono(cs, i, j - 1);
        lemma_concat_step(cs, j - 1);
    }
}

proof fn lemma_run_bytes_m(cs: Seq<Seq<u8>>, r: Seq<u8>, i: int, m: int)
    requires run_chars(cs, r, i), 0 <= m <= r.len(),
    ensures
        coff(cs, i + m) == coff(cs, i) + m, coff(cs, i + m) <= concat(cs).len(),
        forall|m2: int| 0 <= m2 < m ==> #[trigger] concat(cs)[coff(cs, i) + m2] == r[m2],
    decreases m,
{
    if m > 0 {
        lemma_run_bytes_m(cs, r, i, m - 1);
        lemma_concat_step(cs, i + m - 1);
        lemma_concat_prefix(cs, i + m);
        assert(cs[i + (m - 1)] == seq![r[m - 1]]);
        let b = concat(cs.subrange(0, i + m));
        assert(b == concat(cs.subrange(0, i + m - 1)) + seq![r[m - 1]]);
        assert(b[coff(cs, i + m - 1)] == r[m - 1]);
        assert(concat(cs)[coff(cs, i + m - 1)] == b[coff(cs, i + m - 1)]);
    } else {
        lemma_concat_prefix(cs, i);
    }
}

/// A run of single-byte characters lies in the spelled text at the run's byte offset.
pub proof fn lemma_run_bytes(cs: Seq<Seq<u8>>, r: Seq<u8>, i: int)
    requires run_chars(cs, r, i),
    ensures coff(cs, i + r.len()) == coff(cs, i) + r.len(), sub_at(concat(cs), r, coff(cs, i)),
{
    lemma_run_bytes_m(cs, r, i, r.len() as int);
    let t = concat(cs);
    let q = coff(cs, i);
    assert(t.subrange(q, q + r.len()) =~= r) by {
        assert forall|m: int| 0 <= m < r.len() implies #[trigger] t.subrange(q, q + r.len())[m] == r[m] by {
            assert(t[q + m] == r[m]);
        }
    }
}

/// Matching from token `a + m` at character `i`: the rest of the run lies at characters `i ..`.
proof fn lemma_run_lits(cs: Seq<Seq<u8>>, tk: Seq<LikeTok>, r: Seq<u8>, a: int, i: int, m: int)
    requires run_at(tk, r, a), 0 <= m <= r.len(), like_std(cs, tk, i, a + m),
    ensures
        0 <= i && i + (r.len() - m) <= cs.len(),
        forall|m2: int| m <= m2 < r.len() ==> #[trigger] cs[i + (m2 - m)] == seq![r[m2]],
        like_std(cs, tk, i + (r.len() - m), a + r.len()),
    decreases r.len() - m,
{
    if m < r.len() {
        assert(tk[a + m] == LikeTok::Lit(seq![r[m]]));
        assert(0 <= i < cs.len() && cs[i] == seq![r[m]] && like_std(cs, tk, i + 1, a + m + 1));
        lemma_run_lits(cs, tk, r, a, i + 1, m + 1);
        assert forall|m2: int| m <= m2 < r.len() implies #[trigger] cs[i + (m2 - m)] == seq![r[m2]] by {
            if m2 > m {
                assert(cs[(i + 1) + (m2 - (m + 1))] == seq![r[m2]]);
            }
        }
    } else {
        assert(0 <= i <= cs.len());
    }
}

/// A match from token `j <= a` at character `i` passes the run at some character `i2 >= i` and goes on after it.
pub proof fn lemma_run_found(cs: Seq<Seq<u8>>, tk: Seq<LikeTok>, r: Seq<u8>, a: int, i: int, j: int)
    requires run_at(tk, r, a), 0 <= j <= a, like_std(cs, tk, i, j),
    ensures exists|i2: int| i <= i2 && #[trigger] run_chars(cs, r, i2) && like_std(cs, tk, i2 + r.len(), a + r.len()),
    decreases (cs.len() - i) + (tk.len() - j),
{
    if j == a {
        lemma_run_lits(cs, tk, r, a, i, 0);
        assert forall|m: int| 0 <= m < r.len() implies #[trigger] cs[i + m] == seq![r[m]] by {
            assert(cs[i + (m - 0)] == seq![r[m]]);
        }
        assert(run_chars(cs, r, i));
    } else {
        assert(0 <= i <= cs.len() && j < tk.len());
        match tk[j] {
            LikeTok::Lit(c) => {
                lemma_run_found(cs, tk, r, a, i + 1, j + 1);
            },
            LikeTok::One => {
                lemma_run_found(cs, tk, r, a, i + 1, j + 1);
            },
            LikeTok::Any => {
                if like_std(cs, tk, i, j + 1) {
                    lemma_run_found(cs, tk, r, a, i, j + 1);
                } else {
                    lemma_run_found(cs, tk, r, a, i + 1, j);
                }
            },
            LikeTok::Dangling => {},
        }
    }
}

/// A match from token `j <= ps[0]` at character `i` passes the runs in order: they occur in order in the spelled bytes
/// from `i`'s byte offset on.
pub proof fn lemma_runs_need(cs: Seq<Seq<u8>>, tk: Seq<LikeTok>, ss: Seq<Seq<u8>>, ps: Seq<int>, i: int, j: int)
    requires runs_at(tk, ss, ps), ss.len() >= 1 ==> 0 <= j <= ps[0], like_std(cs, tk, i, j),
    ensures 0 <= i <= cs.len(), match_from(concat(cs), ss, coff(cs, i)),
    decreases ss.len(),
{
    assert(0 <= i <= cs.len());
    if ss.len() > 0 {
        let s0 = ss[0];
        let l = s0.len() as int;
        assert(run_at(tk, s0, ps[0]));
        lemma_run_found(cs, tk, s0, ps[0], i, j);
        let i2 = choose|i2: int| i <= i2 && #[trigger] run_chars(cs, s0, i2) && like_std(cs, tk, i2 + s0.len(), ps[0] + s0.len());
        let rest = ss.drop_first();
        let pr = ps.drop_first();
        assert(runs_at(tk, rest, pr)) by {
            assert forall|k: int| 0 <= k < rest.len() implies #[trigger] run_at(tk, rest[k], pr[k]) by {
                assert(run_at(tk, ss[k + 1], ps[k + 1]));
            }
            assert forall|k: int| #![trigger pr[k]] 0 <= k < rest.len() - 1 implies pr[k] + rest[k].len() <= pr[k + 1] by {
                assert(ps[k + 1] + ss[k + 1].len() <= ps[k + 2]);
            }
        }
        if rest.len() >= 1 {
            assert(ps[0] + ss[0].len() <= ps[1]);
            assert(run_at(tk, ss[1], ps[1]));
        }
        lemma_runs_need(cs, tk, rest, pr, i2 + l, ps[0] + l);
        lemma_run_bytes(cs, s0, i2);
        lemma_coff_mono(cs, i, i2);
        let q = coff(cs, i2);
        assert(sub_at(concat(cs), ss[0], q) && match_from(concat(cs), ss.drop_first(), q + ss[0].len()));
    }
}

/// A row with required literals: its `LIKE` does not raise, and without them in order it is false.
pub proof fn lemma_filter_row(v: Seq<u8>, pat: Seq<u8>, ss: Seq<Seq<u8>>)
    requires filter_ok(pat, ss),
    ensures
        like_of(v, pat) is Ok,
        !match_from(v, ss, 0) ==> like_of(v, pat) == Ok::<Val, SqlError>(Val::Bool(false)),
{
    let e = seq![0x5Cu8];
    assert(e.drop_last() =~= Seq::<u8>::empty());
    assert(chars(e.drop_last()) == Seq::<Seq<u8>>::empty());
    assert(!is_cont(e.last()));
    assert(chars(e) =~= seq![seq![0x5Cu8]]);
    assert(escape_of(chars(e)) == Some(seq![0x5Cu8]));
    let tk = toks_of(pat);
    let cs = chars(v);
    lemma_like_mt_std(cs, tk);
    if like_std(cs, tk, 0, 0) {
        let ps = choose|ps: Seq<int>| #[trigger] runs_at(tk, ss, ps);
        assert(run_at(tk, ss[0], ps[0]));
        lemma_runs_need(cs, tk, ss, ps, 0, 0);
        assert(cs.subrange(0, 0) =~= Seq::<Seq<u8>>::empty());
        assert(coff(cs, 0) == 0);
        lemma_concat_chars(v);
    }
}

/// A literal token of one allowed byte.
pub open spec fn good_tok(t: ETok) -> bool {
    match t {
        ETok::Lit(c) => c@.len() == 1 && seg_byte_ok(c@[0]),
        _ => false,
    }
}

/// The bytes of the good tokens `s .. s + l`.
fn run_bytes(toks: &Vec<ETok>, s: usize, l: usize) -> (b: Vec<u8>)
    requires s + l <= toks@.len(), l >= 1, forall|q: int| s <= q < s + l ==> #[trigger] good_tok(toks@[q]),
    ensures run_at(view_toks(toks@), b@, s as int), seg_ok(b@), b@.len() == l,
{
    let n = toks.len();
    let mut b: Vec<u8> = Vec::new();
    let mut m: usize = 0;
    while m < l
        invariant
            s + l <= toks@.len(), n == toks@.len(), m <= l, b@.len() == m,
            forall|q: int| s <= q < s + l ==> #[trigger] good_tok(toks@[q]),
            forall|m2: int| 0 <= m2 < m ==> #[trigger] view_toks(toks@)[s + m2] == LikeTok::Lit(seq![b@[m2]])
                && seg_byte_ok(b@[m2]),
        decreases l - m,
    {
        let ghost q = s + m;
        assert(good_tok(toks@[q]));
        let x = match &toks[s + m] {
            ETok::Lit(c) => c[0],
            _ => { proof { assert(false); } 0u8 },
        };
        proof {
            let c = toks@[q]->Lit_0;
            assert(c@ =~= seq![x]);
            assert(view_toks(toks@)[q] == view_tok(toks@[q]));
        }
        b.push(x);
        m = m + 1;
    }
    proof {
        assert forall|m2: int| 0 <= m2 < b@.len() implies #[trigger] seg_byte_ok(b@[m2]) by {
            assert(view_toks(toks@)[s + m2] == LikeTok::Lit(seq![b@[m2]]) && seg_byte_ok(b@[m2]));
        }
        assert forall|m2: int| 0 <= m2 < b@.len() implies #[trigger] view_toks(toks@)[s + m2] == LikeTok::Lit(seq![b@[m2]]) by {}
    }
    b
}

/// The facts of the runs collected so far: the segments, their token positions in order, all before `cs`.
pub open spec fn collected_ok(tk: Seq<LikeTok>, bytes: Seq<Vec<u8>>, lens: Seq<usize>, pfs: Seq<Prefix>, ss: Seq<Seq<u8>>,
    ps: Seq<int>, cs: int) -> bool
{
    &&& parsed_ok(bytes, lens, pfs, ss)
    &&& segs_ok(ss)
    &&& runs_at(tk, ss, ps)
    &&& forall|k: int| #![trigger ps[k]] 0 <= k < ss.len() ==> ps[k] + ss[k].len() <= cs
}

/// A later bound.
proof fn lemma_collected_mono(tk: Seq<LikeTok>, bytes: Seq<Vec<u8>>, lens: Seq<usize>, pfs: Seq<Prefix>, ss: Seq<Seq<u8>>,
    ps: Seq<int>, cs: int, cs2: int)
    requires collected_ok(tk, bytes, lens, pfs, ss, ps, cs), cs <= cs2,
    ensures collected_ok(tk, bytes, lens, pfs, ss, ps, cs2),
{
    assert forall|k: int| #![trigger ps[k]] 0 <= k < ss.len() implies ps[k] + ss[k].len() <= cs2 by {
        assert(ps[k] + ss[k].len() <= cs);
    }
}

/// One more run `b` at token `s` (at or after `cs`).
proof fn lemma_collect_push(tk: Seq<LikeTok>, bytes: Seq<Vec<u8>>, lens: Seq<usize>, pfs: Seq<Prefix>, ss: Seq<Seq<u8>>,
    ps: Seq<int>, cs: int, b: Vec<u8>, m: usize, pf: Prefix, s: int)
    requires
        collected_ok(tk, bytes, lens, pfs, ss, ps, cs), m as int == b@.len(), prefix_ok(pf, b@), seg_ok(b@),
        run_at(tk, b@, s), cs <= s,
    ensures collected_ok(tk, bytes.push(b), lens.push(m), pfs.push(pf), ss.push(b@), ps.push(s), s + b@.len()),
{
    lemma_parsed_push(bytes, lens, pfs, ss, b, m, pf);
    let ss2 = ss.push(b@);
    let ps2 = ps.push(s);
    assert forall|k: int| 0 <= k < ss2.len() implies #[trigger] seg_ok(ss2[k]) by {
        if k < ss.len() { assert(ss2[k] == ss[k]); }
    }
    assert forall|k: int| 0 <= k < ss2.len() implies #[trigger] run_at(tk, ss2[k], ps2[k]) by {
        if k < ss.len() { assert(ss2[k] == ss[k] && ps2[k] == ps[k]); }
    }
    assert forall|k: int| #![trigger ps2[k]] 0 <= k < ss2.len() - 1 implies ps2[k] + ss2[k].len() <= ps2[k + 1] by {
        assert(ss2[k] == ss[k] && ps2[k] == ps[k]);
        assert(ps[k] + ss[k].len() <= cs);
    }
    assert forall|k: int| #![trigger ps2[k]] 0 <= k < ss2.len() implies ps2[k] + ss2[k].len() <= s + b@.len() by {
        if k < ss.len() { assert(ss2[k] == ss[k] && ps2[k] == ps[k]); assert(ps[k] + ss[k].len() <= cs); }
    }
}

/// Every maximal run of literal tokens of one allowed byte each, in order, as segments; `None` when there is none or a
/// token is a dangling escape.
pub fn required_runs(toks: &Vec<ETok>) -> (r: Option<(Segs, Ghost<Seq<Seq<u8>>>)>)
    ensures
        r matches Some((s, ss)) ==> segs_view_ok(&s, ss@)
            && no_dangling(view_toks(toks@)) && exists|ps: Seq<int>| #[trigger] runs_at(view_toks(toks@), ss@, ps),
{
    let ghost tk = view_toks(toks@);
    let n = toks.len();
    if n == usize::MAX {
        return None;
    }
    let mut bytes: Vec<Vec<u8>> = Vec::new();
    let mut lens: Vec<usize> = Vec::new();
    let mut pfs: Vec<Prefix> = Vec::new();
    let ghost mut ss: Seq<Seq<u8>> = Seq::empty();
    let ghost mut ps: Seq<int> = Seq::empty();
    let mut cs: usize = 0;
    let mut k: usize = 0;
    while k <= n
        invariant
            n == toks@.len(), n < usize::MAX, k <= n + 1, cs <= k, cs <= n, tk == view_toks(toks@),
            k <= n ==> forall|q: int| cs <= q < k ==> #[trigger] good_tok(toks@[q]),
            forall|q: int| 0 <= q < k && q < n ==> !(#[trigger] view_tok(toks@[q]) is Dangling),
            collected_ok(tk, bytes@, lens@, pfs@, ss, ps, cs as int),
        decreases n + 1 - k,
    {
        let good = if k < n {
            match &toks[k] {
                ETok::Lit(c) => c.len() == 1 && c[0] < 0x80u8 && c[0] != 0x25u8 && c[0] != 0x5Fu8 && c[0] != 0x5Cu8,
                ETok::Dangling => { return None; },
                _ => false,
            }
        } else {
            false
        };
        if !good {
            if k > cs {
                let b = run_bytes(toks, cs, k - cs);
                let m = b.len();
                let pf = prefix_of(&b, m);
                proof { lemma_collect_push(tk, bytes@, lens@, pfs@, ss, ps, cs as int, b, m, pf, cs as int); }
                proof { ss = ss.push(b@); ps = ps.push(cs as int); }
                bytes.push(b);
                lens.push(m);
                pfs.push(pf);
            }
            let ghost cs0 = cs as int;
            cs = if k < n { k + 1 } else { n };
            proof {
                if k > cs0 {
                    lemma_collected_mono(tk, bytes@, lens@, pfs@, ss, ps, k as int, cs as int);
                } else {
                    lemma_collected_mono(tk, bytes@, lens@, pfs@, ss, ps, cs0, cs as int);
                }
            }
        }
        k = k + 1;
    }
    if bytes.len() == 0 {
        return None;
    }
    proof {
        assert forall|q: int| 0 <= q < tk.len() implies !(#[trigger] tk[q] is Dangling) by {
            assert(tk[q] == view_tok(toks@[q]));
        }
        assert(runs_at(tk, ss, ps));
    }
    let segs = segs_new(bytes, lens, pfs, Ghost(ss));
    Some((segs, Ghost(ss)))
}

} // verus!
