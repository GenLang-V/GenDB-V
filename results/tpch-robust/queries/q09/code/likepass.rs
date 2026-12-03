//! The part bitmap for any pattern (no dangling escape, at most 63 tokens) over names of any bytes: tasks over word
//! ranges run the compiled pattern (`common::like_nfa`) on every name; each task allocates its words itself.
//! `None` when the pattern does not compile; then the same tasks run the matcher of the `LIKE` semantics
//! (`like_mt`, tokens once per task; ASCII names byte by byte without a copy, `amt_mt`) on every name
//! (`part_pass_general_par`), which also finds a name whose `LIKE` raises.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::Literal;
use crate::spec::chars::chars;
use crate::spec::fns::like::*;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::normal_form::*;
use crate::agent::columns::*;
use crate::agent::partmatch::*;
use crate::agent::common::bits::*;
use crate::agent::common::split::*;
use crate::agent::common::like_nfa::*;
use crate::agent::common::hindex::run_tasks;
use crate::exec::chars::chars_exec;
use crate::exec::fns::like::{ETok, view_tok, view_toks, like_tokens_exec, like_mt_exec, like_end_exec};
use crate::agent::common::like_contains::{ascii, lemma_chars_ascii};

verus! {

/// The pattern's tokens.
pub open spec fn ptoks(ps: Seq<Literal>) -> Seq<LikeTok> { like_tokens(chars(pat_of(ps)), Some(bslash()), 0) }

/// Words `w0..w1` of the bitmap of part names matching the compiled pattern, allocated in `run`.
pub struct LikeTask {
    pub poffs: &'static [i64],
    pub pbytes: &'static [u8],
    pub np: usize,
    pub prog: Arc<LikeProg>,
    pub w0: usize,
    pub w1: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for LikeTask {
    type Output = (Vec<u64>, bool);

    open spec fn pre(&self) -> bool {
        &&& names_ok(self.poffs@, self.pbytes@, self.np as int, self.sv@)
        &&& prog_ok(*self.prog, ptoks(self.ps@))
        &&& self.w0 <= self.w1 <= nwords(self.np as int)
        &&& self.np + 128 < usize::MAX
    }

    open spec fn post(&self, out: (Vec<u64>, bool)) -> bool {
        out.1 ==> out.0@.len() == self.w1 - self.w0 && words_ok(out.0@, self.w0 as int, self.sv@, self.ps@)
            && rows_like_ok(self.sv@, self.ps@, self.w0 * 64, self.w1 * 64)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.w0 as u64, self.w1 as u64)
    }

    fn run(self) -> (out: (Vec<u64>, bool)) {
        let LikeTask { poffs, pbytes, np, prog, w0, w1, sv, ps } = self;
        let ghost sv = sv@;
        let ghost ps = ps@;
        let ghost toks = ptoks(ps);
        let prog: &LikeProg = &*prog;
        let nw = w1 - w0;
        let mut out: Vec<u64> = Vec::with_capacity(nw);
        let mut i: usize = 0;
        while i < nw
            invariant
                i <= nw, nw == w1 - w0, out@.len() == i, w1 <= nwords(np as int), np + 128 < usize::MAX,
                names_ok(poffs@, pbytes@, np as int, sv), prog_ok(*prog, toks), toks == ptoks(ps),
                forall|x: int, b: int| 0 <= x < i && 0 <= b < 64 ==>
                    #[trigger] bit(out@[x], b as u64) == ((w0 + x) * 64 + b < n_p(sv) && match_bit(sv, ps, (w0 + x) * 64 + b)),
                forall|r: int| w0 * 64 <= r < (w0 + i) * 64 && r < n_p(sv) ==> #[trigger] like_ok(pname(sv, r), pat_of(ps)),
            decreases nw - i,
        {
            let mut word: u64 = 0;
            let mut b: u64 = 0;
            proof { assert forall|bb: u64| bb < 64 implies !#[trigger] bit(word, bb) by { lemma_bit_zero(bb); } }
            while b < 64
                invariant
                    b <= 64, i < nw, nw == w1 - w0, w1 <= nwords(np as int), np + 128 < usize::MAX, out@.len() == i,
                    names_ok(poffs@, pbytes@, np as int, sv), prog_ok(*prog, toks), toks == ptoks(ps),
                    forall|bb: u64| bb < 64 ==> #[trigger] bit(word, bb) == (bb < b && (w0 + i) * 64 + bb < n_p(sv)
                        && match_bit(sv, ps, (w0 + i) * 64 + bb)),
                    forall|r: int| w0 * 64 <= r < (w0 + i) * 64 + b && r < n_p(sv) ==> #[trigger] like_ok(pname(sv, r), pat_of(ps)),
                decreases 64 - b,
            {
                let r = (w0 + i) * 64 + b as usize;
                let mut hit: u64 = 0;
                if r < np {
                    let (s, e) = name_bounds(poffs, pbytes, np, r, Ghost(sv));
                    match like_run(pbytes, s, e, prog, Ghost(toks)) {
                        Some(t) => {
                            proof {
                                lemma_like_std(pname(sv, r as int), pat_of(ps), toks);
                                assert(match_bit(sv, ps, r as int) == t);
                            }
                            if t { hit = 1; }
                        },
                        None => { return (out, false); },
                    }
                }
                let old = word;
                proof { assert(!bit(old, b)); }
                word = old | (hit << b);
                proof {
                    assert forall|bb: u64| bb < 64 implies #[trigger] bit(word, bb) == (bb < b + 1 && (w0 + i) * 64 + bb < n_p(sv)
                        && match_bit(sv, ps, (w0 + i) * 64 + bb)) by {
                        lemma_bit_set(old, hit, b, bb);
                    }
                    assert forall|q: int| w0 * 64 <= q < (w0 + i) * 64 + b + 1 && q < n_p(sv) implies #[trigger] like_ok(pname(sv, q), pat_of(ps)) by {
                        if q == r as int { lemma_like_std(pname(sv, q), pat_of(ps), toks); }
                    }
                }
                b = b + 1;
            }
            let ghost o0 = out@;
            out.push(word);
            proof {
                assert forall|x: int, bb: int| 0 <= x < i + 1 && 0 <= bb < 64 implies
                    #[trigger] bit(out@[x], bb as u64) == ((w0 + x) * 64 + bb < n_p(sv) && match_bit(sv, ps, (w0 + x) * 64 + bb)) by {
                    if x < i { assert(out@[x] == o0[x]); }
                }
            }
            i = i + 1;
        }
        proof {
            assert(words_ok(out@, w0 as int, sv, ps));
        }
        (out, true)
    }
}

/// The part bitmap by the compiled pattern, `None` when the pattern does not compile or a run did not settle.
pub fn part_pass_nfa(c: &Cols, pat: &[u8], workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<Option<Vec<u64>>, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, pat@ == pat_of(ps), c.np + 128 < usize::MAX,
    ensures r matches Ok(Some(bits)) ==> bits_ok(bits@, sv, ps) && likes_all_ok(sv, ps),
{
    let prog = match compile(pat) { Some(p) => p, None => { return Ok(None); } };
    let prog = Arc::new(prog);
    let np = c.np;
    let nw = np / 64 + if np % 64 == 0 { 0 } else { 1 };
    assert(nw == nwords(np as int));
    let k = { let w = nw / 0x100 + 1; if w < workers { w } else { workers } };
    let mut tasks: Vec<LikeTask> = Vec::new();
    let mut t: usize = 0;
    while t < k
        invariant
            t <= k, 1 <= k <= workers, workers <= MAX_WORKERS, tasks@.len() == t, nw == nwords(np as int), np == c.np,
            cols_ok(*c, sv), prog_ok(*prog, ptoks(ps)), np + 128 < usize::MAX,
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).pre() && tasks@[j].sv@ == sv && tasks@[j].ps@ == ps
                && tasks@[j].w0 == split(nw as int, k as int, j) && tasks@[j].w1 == split(nw as int, k as int, j + 1),
        decreases k - t,
    {
        proof { lemma_split(nw as int, k as int, t as int, t + 1); lemma_split(nw as int, k as int, t + 1, k as int); }
        let w0 = split_exec(nw, k, t);
        let w1 = split_exec(nw, k, t + 1);
        tasks.push(LikeTask { poffs: c.poffs, pbytes: c.pbytes, np, prog: prog.clone(), w0, w1, sv: Ghost(sv), ps: Ghost(ps) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match run_tasks(tasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    // concatenate the words in task order
    let mut bits: Vec<u64> = Vec::new();
    let mut j: usize = 0;
    while j < k
        invariant
            j <= k, 1 <= k, outs@.len() == k, tv.len() == k, nw == nwords(np as int), np == c.np, cols_ok(*c, sv),
            forall|q: int| 0 <= q < k ==> #[trigger] tv[q].post(outs@[q]) && tv[q].sv@ == sv && tv[q].ps@ == ps
                && tv[q].w0 == split(nw as int, k as int, q) && tv[q].w1 == split(nw as int, k as int, q + 1),
            bits@.len() == split(nw as int, k as int, j as int),
            words_ok(bits@, 0, sv, ps) && rows_like_ok(sv, ps, 0, (bits@.len() * 64) as int),
        decreases k - j,
    {
        proof { lemma_split(nw as int, k as int, j as int, j + 1); }
        let ghost before = bits@;
        let ghost task = tv[j as int];
        assert(task.post(outs@[j as int]));
        if !outs[j].1 {
            return Ok(None);
        }
        let n_out = outs[j].0.len();
        let mut q: usize = 0;
        while q < n_out
            invariant
                q <= n_out, n_out == outs@[j as int].0@.len(), j < k, outs@.len() == k,
                bits@.len() == before.len() + q, before.len() == task.w0,
                forall|x: int| 0 <= x < before.len() ==> bits@[x] == #[trigger] before[x],
                forall|x: int| 0 <= x < q ==> bits@[before.len() + x] == #[trigger] outs@[j as int].0@[x],
            decreases n_out - q,
        {
            bits.push(outs[j].0[q]);
            q = q + 1;
        }
        proof {
            let o = outs@[j as int];
            assert(words_ok(o.0@, task.w0 as int, sv, ps));
            assert forall|i: int, b: int| 0 <= i < bits@.len() && 0 <= b < 64 implies
                #[trigger] bit(bits@[i], b as u64) == ((0 + i) * 64 + b < n_p(sv) && match_bit(sv, ps, (0 + i) * 64 + b)) by {
                if i < before.len() {
                    assert(bits@[i] == before[i]);
                } else {
                    let x = i - before.len();
                    assert(bits@[before.len() + x] == o.0@[x]);
                    assert(bit(o.0@[x], b as u64) == ((task.w0 + x) * 64 + b < n_p(sv) && match_bit(sv, ps, (task.w0 + x) * 64 + b)));
                }
            }
            assert(rows_like_ok(sv, ps, task.w0 * 64, task.w1 * 64));
        }
        j = j + 1;
    }
    proof {
        lemma_split(nw as int, k as int, k as int, k as int);
        assert(bits@.len() == nw);
        assert forall|u: int| 0 <= u < 64 * bits@.len() implies #[trigger] word_bit(bits@, u) == (u < n_p(sv) && match_bit(sv, ps, u)) by {
            let i = u / 64;
            let b = u % 64;
            assert(bit(bits@[i], b as u64) == ((0 + i) * 64 + b < n_p(sv) && match_bit(sv, ps, (0 + i) * 64 + b)));
            assert((0 + i) * 64 + b == u);
        }
        assert(bits_ok(bits@, sv, ps));
        assert forall|r: int| 0 <= r < n_p(sv) implies #[trigger] like_ok(pname(sv, r), pat_of(ps)) by {
            assert(r < bits@.len() * 64);
        }
    }
    Ok(Some(bits))
}

// ------------------------------------------------------------------------------------------------ the verified LIKE

/// `name LIKE pat ESCAPE '\\'` is `like_mt` of the name's characters and the pattern's tokens.
proof fn lemma_like_mt_res(name: Seq<u8>, pat: Seq<u8>)
    ensures like_res(name, pat) == match like_mt(chars(name), like_tokens(chars(pat), Some(bslash()), 0), 0, 0) {
        Ok(m) => Ok::<Val, SqlError>(Val::Bool(m is Match)),
        Err(e) => Err(e),
    },
{
    let bs = seq![92u8];
    assert(ascii(bs)) by { assert forall|i: int| 0 <= i < bs.len() implies #[trigger] bs[i] < 0x80u8 by {} }
    lemma_chars_ascii(bs);
    assert(chars(bs) =~= seq![bslash()]);
    assert(esc_bytes() == bs);
}

/// The characters of an ASCII text: one byte each.
pub open spec fn bchars(b: Seq<u8>) -> Seq<Seq<u8>> { Seq::new(b.len(), |i: int| seq![b[i]]) }

/// Bytes `s..e` of `b` are ASCII (`false` may also mean nothing).
fn bytes_ascii(b: &[u8], s: usize, e: usize) -> (r: bool)
    requires s <= e <= b@.len(),
    ensures r ==> ascii(b@.subrange(s as int, e as int)),
{
    let mut k = s;
    while k < e
        invariant s <= k <= e, e <= b@.len(), forall|q: int| s <= q < k ==> #[trigger] b@[q] < 0x80u8,
        decreases e - k,
    {
        if b[k] >= 0x80u8 { return false; }
        k = k + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < b@.subrange(s as int, e as int).len() implies
            #[trigger] b@.subrange(s as int, e as int)[i] < 0x80u8 by { assert(b@.subrange(s as int, e as int)[i] == b@[s + i]); }
    }
    true
}

/// `like_mt` over the ASCII text `b[s..e]` (as `exec::fns::like::like_mt_exec`, without copies).
fn amt_mt(b: &[u8], s: usize, e: usize, p: &Vec<ETok>, i0: usize, j0: usize) -> (r: Result<LikeRes, SqlError>)
    requires s <= e <= b@.len(), i0 <= e - s, j0 <= p.len(),
    ensures r == like_mt(bchars(b@.subrange(s as int, e as int)), view_toks(p@), i0 as int, j0 as int),
    decreases p.len() - j0, 0int, e - s - i0,
{
    let ghost tv = bchars(b@.subrange(s as int, e as int));
    let ghost pv = view_toks(p@);
    let n = e - s;
    let mut i = i0;
    let mut j = j0;
    loop
        invariant
            i0 <= i <= n, n == e - s, s <= e <= b@.len(), j0 <= j <= p.len(),
            tv == bchars(b@.subrange(s as int, e as int)), pv == view_toks(p@), tv.len() == n,
            like_mt(tv, pv, i as int, j as int) == like_mt(tv, pv, i0 as int, j0 as int),
        decreases p.len() - j,
    {
        if i < n && j < p.len() {
            assert(pv[j as int] == view_tok(p@[j as int]));
            match &p[j] {
                ETok::Dangling => {
                    return Err(SqlError::InvalidEscapeSequence);
                },
                ETok::Lit(c) => {
                    let x = b[s + i];
                    assert(tv[i as int] == seq![x]);
                    if c.len() == 1 && c[0] == x {
                        assert(c@ =~= seq![x]);
                        i = i + 1;
                        j = j + 1;
                    } else {
                        assert(c@ != tv[i as int]) by { if c@ == seq![x] { assert(c@.len() == 1 && c@[0] == x); } }
                        return Ok(LikeRes::NoMatch);
                    }
                },
                ETok::One => {
                    i = i + 1;
                    j = j + 1;
                },
                ETok::Any => {
                    return amt_any(b, s, e, p, i, j + 1);
                },
            }
        } else if i < n {
            return Ok(LikeRes::NoMatch);
        } else {
            return like_end_exec(p, j);
        }
    }
}

/// `like_any` over the ASCII text `b[s..e]`.
fn amt_any(b: &[u8], s: usize, e: usize, p: &Vec<ETok>, i0: usize, j0: usize) -> (r: Result<LikeRes, SqlError>)
    requires s <= e <= b@.len(), i0 <= e - s, j0 <= p.len(),
    ensures r == like_any(bchars(b@.subrange(s as int, e as int)), view_toks(p@), i0 as int, j0 as int),
    decreases p.len() - j0, 2int, e - s - i0,
{
    let ghost tv = bchars(b@.subrange(s as int, e as int));
    let ghost pv = view_toks(p@);
    let n = e - s;
    let mut i = i0;
    let mut j = j0;
    loop
        invariant
            i0 <= i <= n, n == e - s, s <= e <= b@.len(), j0 <= j <= p.len(),
            tv == bchars(b@.subrange(s as int, e as int)), pv == view_toks(p@), tv.len() == n,
            like_any(tv, pv, i as int, j as int) == like_any(tv, pv, i0 as int, j0 as int),
        decreases p.len() - j,
    {
        if j < p.len() {
            assert(pv[j as int] == view_tok(p@[j as int]));
            match &p[j] {
                ETok::Any => {
                    j = j + 1;
                },
                ETok::One => {
                    if i < n {
                        i = i + 1;
                        j = j + 1;
                    } else {
                        return Ok(LikeRes::Abort);
                    }
                },
                ETok::Dangling => {
                    return Err(SqlError::InvalidEscapeSequence);
                },
                ETok::Lit(_) => {
                    return amt_scan(b, s, e, p, i, j);
                },
            }
        } else {
            return Ok(LikeRes::Match);
        }
    }
}

/// `like_scan` over the ASCII text `b[s..e]`.
fn amt_scan(b: &[u8], s: usize, e: usize, p: &Vec<ETok>, k0: usize, j: usize) -> (r: Result<LikeRes, SqlError>)
    requires s <= e <= b@.len(), k0 <= e - s, j <= p.len(),
    ensures r == like_scan(bchars(b@.subrange(s as int, e as int)), view_toks(p@), k0 as int, j as int),
    decreases p.len() - j, 1int, e - s - k0,
{
    let ghost tv = bchars(b@.subrange(s as int, e as int));
    let ghost pv = view_toks(p@);
    let n = e - s;
    // a one-byte literal at `j`: a position whose byte differs gives `NoMatch` without a call
    let lit1: Option<u8> = if j < p.len() {
        match &p[j] {
            ETok::Lit(c) => if c.len() == 1 { Some(c[0]) } else { None },
            _ => None,
        }
    } else { None };
    proof {
        if lit1 is Some {
            assert(pv[j as int] == view_tok(p@[j as int]));
            let c = p@[j as int]->Lit_0;
            assert(c@ =~= seq![lit1->Some_0]);
        }
    }
    let mut k = k0;
    while k < n
        invariant
            k0 <= k <= n, n == e - s, s <= e <= b@.len(), j <= p.len(),
            tv == bchars(b@.subrange(s as int, e as int)), pv == view_toks(p@), tv.len() == n,
            like_scan(tv, pv, k as int, j as int) == like_scan(tv, pv, k0 as int, j as int),
            lit1 matches Some(x) ==> j < p.len() && pv[j as int] == LikeTok::Lit(seq![x]),
        decreases n - k,
    {
        let skip = match lit1 { Some(x) => b[s + k] != x, None => false };
        if skip {
            proof {
                let x = lit1->Some_0;
                assert(tv[k as int] == seq![b@[s + k]]);
                assert(tv[k as int][0] != seq![x][0]);
                assert(like_mt(tv, pv, k as int, j as int) == Ok::<LikeRes, SqlError>(LikeRes::NoMatch));
            }
            k = k + 1;
        } else {
            let r = amt_mt(b, s, e, p, k, j);
            match r {
                Ok(LikeRes::NoMatch) => {
                    k = k + 1;
                },
                _ => {
                    return r;
                },
            }
        }
    }
    Ok(LikeRes::Abort)
}

/// Words `w0..w1` of the bitmap by `like_mt` on each name (or `false` and a row whose `LIKE` raises), allocated in
/// `run`.
pub struct GLikeTask {
    pub poffs: &'static [i64],
    pub pbytes: &'static [u8],
    pub np: usize,
    pub pat: &'static [u8],
    pub w0: usize,
    pub w1: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for GLikeTask {
    type Output = (Vec<u64>, bool, usize);

    open spec fn pre(&self) -> bool {
        &&& names_ok(self.poffs@, self.pbytes@, self.np as int, self.sv@)
        &&& self.pat@ == pat_of(self.ps@)
        &&& self.w0 <= self.w1 <= nwords(self.np as int)
        &&& self.np + 128 < usize::MAX
    }

    open spec fn post(&self, out: (Vec<u64>, bool, usize)) -> bool {
        &&& out.1 ==> out.0@.len() == self.w1 - self.w0 && words_ok(out.0@, self.w0 as int, self.sv@, self.ps@)
            && rows_like_ok(self.sv@, self.ps@, self.w0 * 64, self.w1 * 64)
        &&& !out.1 ==> out.2 < n_p(self.sv@) && !like_ok(pname(self.sv@, out.2 as int), pat_of(self.ps@))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.w0 as u64, self.w1 as u64)
    }

    fn run(self) -> (out: (Vec<u64>, bool, usize)) {
        let (poffs, pbytes, np, pat, w0, w1) = (self.poffs, self.pbytes, self.np, self.pat, self.w0, self.w1);
        let ghost sv = self.sv@;
        let ghost ps = self.ps@;
        // the pattern's tokens, once per task
        let pv = copy_range(pat, 0, pat.len());
        let pc = chars_exec(&pv);
        let mut eb: Vec<u8> = Vec::new();
        eb.push(92u8);
        let esc: Option<Vec<u8>> = Some(eb);
        proof {
            assert(pat@.subrange(0, pat@.len() as int) =~= pat@);
            assert(eb@ =~= bslash());
        }
        let toks = like_tokens_exec(&pc, &esc);
        let nw = w1 - w0;
        let mut out: Vec<u64> = Vec::with_capacity(nw);
        let mut i: usize = 0;
        while i < nw
            invariant
                i <= nw, nw == w1 - w0, out@.len() == i, w1 <= nwords(np as int), np + 128 < usize::MAX,
                sv == self.sv@, ps == self.ps@,
                names_ok(poffs@, pbytes@, np as int, sv), view_toks(toks@) == ptoks(ps),
                forall|x: int, b: int| 0 <= x < i && 0 <= b < 64 ==>
                    #[trigger] bit(out@[x], b as u64) == ((w0 + x) * 64 + b < n_p(sv) && match_bit(sv, ps, (w0 + x) * 64 + b)),
                forall|r: int| w0 * 64 <= r < (w0 + i) * 64 && r < n_p(sv) ==> #[trigger] like_ok(pname(sv, r), pat_of(ps)),
            decreases nw - i,
        {
            let mut word: u64 = 0;
            let mut b: u64 = 0;
            proof { assert forall|bb: u64| bb < 64 implies !#[trigger] bit(word, bb) by { lemma_bit_zero(bb); } }
            while b < 64
                invariant
                    b <= 64, i < nw, nw == w1 - w0, w1 <= nwords(np as int), np + 128 < usize::MAX, out@.len() == i,
                    sv == self.sv@, ps == self.ps@,
                    names_ok(poffs@, pbytes@, np as int, sv), view_toks(toks@) == ptoks(ps),
                    forall|bb: u64| bb < 64 ==> #[trigger] bit(word, bb) == (bb < b && (w0 + i) * 64 + bb < n_p(sv)
                        && match_bit(sv, ps, (w0 + i) * 64 + bb)),
                    forall|r: int| w0 * 64 <= r < (w0 + i) * 64 + b && r < n_p(sv) ==> #[trigger] like_ok(pname(sv, r), pat_of(ps)),
                decreases 64 - b,
            {
                let r = (w0 + i) * 64 + b as usize;
                let mut hit: u64 = 0;
                if r < np {
                    let (s0, e0) = name_bounds(poffs, pbytes, np, r, Ghost(sv));
                    let ghost name = pname(sv, r as int);
                    // ASCII names byte by byte without a copy; other names by their characters
                    let res = if bytes_ascii(pbytes, s0, e0) {
                        proof { lemma_chars_ascii(name); assert(chars(name) =~= bchars(name)); }
                        amt_mt(pbytes, s0, e0, &toks, 0, 0)
                    } else {
                        let nb = copy_range(pbytes, s0, e0);
                        let tc = chars_exec(&nb);
                        like_mt_exec(&tc, &toks, 0, 0)
                    };
                    proof { lemma_like_mt_res(name, pat_of(ps)); }
                    match res {
                        Ok(LikeRes::Match) => { hit = 1; },
                        Ok(_) => {},
                        Err(_) => { return (out, false, r); },
                    }
                    proof {
                        assert(like_ok(pname(sv, r as int), pat_of(ps)));
                        assert(hit == 1 <==> match_bit(sv, ps, r as int));
                    }
                }
                let old = word;
                proof { assert(!bit(old, b)); }
                word = old | (hit << b);
                proof {
                    assert forall|bb: u64| bb < 64 implies #[trigger] bit(word, bb) == (bb < b + 1 && (w0 + i) * 64 + bb < n_p(sv)
                        && match_bit(sv, ps, (w0 + i) * 64 + bb)) by {
                        lemma_bit_set(old, hit, b, bb);
                    }
                }
                b = b + 1;
            }
            let ghost o0 = out@;
            out.push(word);
            proof {
                assert forall|x: int, bb: int| 0 <= x < i + 1 && 0 <= bb < 64 implies
                    #[trigger] bit(out@[x], bb as u64) == ((w0 + x) * 64 + bb < n_p(sv) && match_bit(sv, ps, (w0 + x) * 64 + bb)) by {
                    if x < i { assert(out@[x] == o0[x]); }
                }
            }
            i = i + 1;
        }
        (out, true, 0)
    }
}

/// The part bitmap by the verified `LIKE` in tasks over word ranges: `Ok(bits)`, or `Err(r)` with a part row whose
/// `LIKE` raises.
pub fn part_pass_general_par(c: &Cols, pat: &'static [u8], workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<Result<Vec<u64>, usize>, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, pat@ == pat_of(ps), c.np + 128 < usize::MAX,
    ensures
        r matches Ok(Ok(bits)) ==> bits_ok(bits@, sv, ps) && likes_all_ok(sv, ps),
        r matches Ok(Err(p)) ==> p < n_p(sv) && !like_ok(pname(sv, p as int), pat_of(ps)),
{
    let np = c.np;
    let nw = np / 64 + if np % 64 == 0 { 0 } else { 1 };
    assert(nw == nwords(np as int));
    let k = { let w = nw / 0x40 + 1; if w < 4 * workers { w } else { 4 * workers } };
    let mut tasks: Vec<GLikeTask> = Vec::new();
    let mut t: usize = 0;
    while t < k
        invariant
            t <= k, 1 <= k, tasks@.len() == t, nw == nwords(np as int), np == c.np,
            cols_ok(*c, sv), pat@ == pat_of(ps), np + 128 < usize::MAX,
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).pre() && tasks@[j].sv@ == sv && tasks@[j].ps@ == ps
                && tasks@[j].w0 == split(nw as int, k as int, j) && tasks@[j].w1 == split(nw as int, k as int, j + 1),
        decreases k - t,
    {
        proof { lemma_split(nw as int, k as int, t as int, t + 1); lemma_split(nw as int, k as int, t + 1, k as int); }
        let w0 = split_exec(nw, k, t);
        let w1 = split_exec(nw, k, t + 1);
        tasks.push(GLikeTask { poffs: c.poffs, pbytes: c.pbytes, np, pat, w0, w1, sv: Ghost(sv), ps: Ghost(ps) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match run_tasks(tasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    // a row whose LIKE raises, else the words concatenated in task order
    let mut j: usize = 0;
    while j < k
        invariant j <= k, outs@.len() == k, tv.len() == k,
            forall|q: int| 0 <= q < k ==> #[trigger] tv[q].post(outs@[q]) && tv[q].sv@ == sv && tv[q].ps@ == ps,
            forall|q: int| 0 <= q < j ==> (#[trigger] outs@[q]).1,
        decreases k - j,
    {
        proof { assert(tv[j as int].post(outs@[j as int])); }
        if !outs[j].1 {
            return Ok(Err(outs[j].2));
        }
        j = j + 1;
    }
    let mut bits: Vec<u64> = Vec::new();
    let mut j: usize = 0;
    while j < k
        invariant
            j <= k, 1 <= k, outs@.len() == k, tv.len() == k, nw == nwords(np as int), np == c.np, cols_ok(*c, sv),
            forall|q: int| 0 <= q < k ==> #[trigger] tv[q].post(outs@[q]) && tv[q].sv@ == sv && tv[q].ps@ == ps
                && tv[q].w0 == split(nw as int, k as int, q) && tv[q].w1 == split(nw as int, k as int, q + 1),
            forall|q: int| 0 <= q < k ==> (#[trigger] outs@[q]).1,
            bits@.len() == split(nw as int, k as int, j as int),
            words_ok(bits@, 0, sv, ps) && rows_like_ok(sv, ps, 0, (bits@.len() * 64) as int),
        decreases k - j,
    {
        proof { lemma_split(nw as int, k as int, j as int, j + 1); }
        let ghost before = bits@;
        let ghost task = tv[j as int];
        assert(task.post(outs@[j as int]));
        let n_out = outs[j].0.len();
        let mut q: usize = 0;
        while q < n_out
            invariant
                q <= n_out, n_out == outs@[j as int].0@.len(), j < k, outs@.len() == k,
                bits@.len() == before.len() + q, before.len() == task.w0,
                forall|x: int| 0 <= x < before.len() ==> bits@[x] == #[trigger] before[x],
                forall|x: int| 0 <= x < q ==> bits@[before.len() + x] == #[trigger] outs@[j as int].0@[x],
            decreases n_out - q,
        {
            bits.push(outs[j].0[q]);
            q = q + 1;
        }
        proof {
            let o = outs@[j as int];
            assert(o.1);
            assert(words_ok(o.0@, task.w0 as int, sv, ps));
            assert forall|i: int, b: int| 0 <= i < bits@.len() && 0 <= b < 64 implies
                #[trigger] bit(bits@[i], b as u64) == ((0 + i) * 64 + b < n_p(sv) && match_bit(sv, ps, (0 + i) * 64 + b)) by {
                if i < before.len() {
                    assert(bits@[i] == before[i]);
                } else {
                    let x = i - before.len();
                    assert(bits@[before.len() + x] == o.0@[x]);
                    assert(bit(o.0@[x], b as u64) == ((task.w0 + x) * 64 + b < n_p(sv) && match_bit(sv, ps, (task.w0 + x) * 64 + b)));
                }
            }
            assert(rows_like_ok(sv, ps, task.w0 * 64, task.w1 * 64));
        }
        j = j + 1;
    }
    proof {
        lemma_split(nw as int, k as int, k as int, k as int);
        assert(bits@.len() == nw);
        assert forall|u: int| 0 <= u < 64 * bits@.len() implies #[trigger] word_bit(bits@, u) == (u < n_p(sv) && match_bit(sv, ps, u)) by {
            let i = u / 64;
            let b = u % 64;
            assert(bit(bits@[i], b as u64) == ((0 + i) * 64 + b < n_p(sv) && match_bit(sv, ps, (0 + i) * 64 + b)));
            assert((0 + i) * 64 + b == u);
        }
        assert(bits_ok(bits@, sv, ps));
        assert forall|r: int| 0 <= r < n_p(sv) implies #[trigger] like_ok(pname(sv, r), pat_of(ps)) by {
            assert(r < bits@.len() * 64);
        }
    }
    Ok(Ok(bits))
}

} // verus!
