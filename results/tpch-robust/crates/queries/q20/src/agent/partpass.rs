//! The part pass: the keys of the part rows whose name matches `$1`, in row order (`pkeys`).
//!
//! Fast path (`part_keys_fast`): for a pattern `'lit%'` (`common::like_prefix`), each task tests the names of a
//! range of part rows with the byte test `prefix_match` (exactly `LIKE` there, and never an error) and writes the
//! keys of the matching rows into its preallocated output; the outputs are joined in task order. Other patterns
//! without a dangling escape (`part_keys_par`): parallel tasks with a substring search and a segment matcher on the
//! name bytes (`common::like_dp`); a name that is not ASCII is matched on a proxy text, or by the verified `LIKE`
//! when the pattern has a literal that is not one ASCII byte. General path (`part_keys_general`, serial; only for a
//! pattern with a dangling escape): the verified `LIKE` on every name, which also finds a name whose `LIKE` raises.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::exec::value::{EVal, view_result};
use crate::exec::fns::like::like_value_exec;
use crate::link::query::text_at;
use crate::agent::tables::*;
use crate::agent::params::pat_of;
use crate::agent::normal::*;
use crate::agent::cols::*;
use crate::agent::common::selection::*;
use crate::agent::common::like_prefix::*;
use crate::agent::common::split::*;
use crate::agent::common::like_dp::*;
use crate::agent::common::append::append_i64;
use crate::agent::keys::{KeyBits, kb_ok, kb_wf, in_span, coarse_hit, zero_words, key_off, lemma_contains_push, MIX_C, MIX_G};
use crate::agent::common::bitset::{wbit, wbit_set, lemma_word_pos};
use crate::agent::common::hidx::Hidx;
use crate::spec::chars::chars;
use crate::spec::fns::like::{LikeTok, like_tokens, like_std};
use crate::exec::fns::like::{like_tokens_exec, view_toks, view_tok, ETok};
use crate::exec::chars::chars_exec;
use crate::bridge::fns::like::no_dangling;
use crate::agent::named::{Named, NamedSrc, PassOut, nsrc_ok, nsrc_share, named_range, srows_ok, named_ok};

verus! {

// ------------------------------------------------------------------------------------------------ specification

/// Part row `p` matches `$1`.
pub open spec fn pm(sv: StoresView, ps: Seq<Literal>) -> spec_fn(int) -> bool { |p: int| pmatch(sv, ps, p) }

/// The keys of the matching part rows of `[lo, hi)`, in row order.
pub open spec fn pkeys(sv: StoresView, ps: Seq<Literal>, lo: int, hi: int) -> Seq<int> {
    range_filter(lo, hi, pm(sv, ps)).map_values(|p: int| pk(sv)[p] as int)
}

/// `out[0..n]` holds the keys `keys`.
pub open spec fn keys_out(out: Seq<i64>, n: int, keys: Seq<int>) -> bool {
    &&& n == keys.len() && n <= out.len()
    &&& forall|t: int| 0 <= t < n ==> #[trigger] out[t] as int == keys[t]
}

/// The keys of one more row.
proof fn lemma_pkeys_step(sv: StoresView, ps: Seq<Literal>, lo: int, r: int)
    requires lo <= r,
    ensures pkeys(sv, ps, lo, r + 1) == if pmatch(sv, ps, r) { pkeys(sv, ps, lo, r).push(pk(sv)[r] as int) } else { pkeys(sv, ps, lo, r) },
{
    let f = pm(sv, ps);
    assert(range_filter(lo, r + 1, f) == if f(r) { range_filter(lo, r, f).push(r) } else { range_filter(lo, r, f) });
    if f(r) {
        assert(pkeys(sv, ps, lo, r + 1) =~= pkeys(sv, ps, lo, r).push(pk(sv)[r] as int));
    }
}

/// Adjacent ranges' keys concatenate.
proof fn lemma_pkeys_concat(sv: StoresView, ps: Seq<Literal>, lo: int, mid: int, hi: int)
    requires lo <= mid <= hi,
    ensures pkeys(sv, ps, lo, mid) + pkeys(sv, ps, mid, hi) == pkeys(sv, ps, lo, hi),
{
    lemma_range_filter_concat(lo, mid, hi, pm(sv, ps));
    assert(pkeys(sv, ps, lo, mid) + pkeys(sv, ps, mid, hi) =~= pkeys(sv, ps, lo, hi));
}

/// For a prefix pattern, part row `p` matches exactly when its name passes the byte test, and its `LIKE` never
/// raises.
pub proof fn lemma_pmatch_prefix(sv: StoresView, ps: Seq<Literal>, p: int)
    requires prefix_pattern(pat_of(ps)),
    ensures
        pmatch(sv, ps, p) == prefix_match(pname(sv, p), prefix_lit(pat_of(ps))),
        like_ok(pname(sv, p), pat_of(ps)),
{
    assert(esc() =~= backslash());
    lemma_like_prefix(pname(sv, p), pat_of(ps));
}

/// The part keys of all rows are the keys of the matching rows: `in_part`.
pub proof fn lemma_pkeys_in_part(sv: StoresView, ps: Seq<Literal>, v: int)
    ensures pkeys(sv, ps, 0, n_p(sv) as int).contains(v) == in_part(sv, ps, v),
{
    let f = pm(sv, ps);
    let rf = range_filter(0, n_p(sv) as int, f);
    let ks = pkeys(sv, ps, 0, n_p(sv) as int);
    lemma_range_filter_members(0, n_p(sv) as int, f);
    if ks.contains(v) {
        let t = choose|t: int| 0 <= t < ks.len() && ks[t] == v;
        let p = rf[t];
        assert(0 <= p < n_p(sv) && f(p));
        assert(pk(sv)[p] as int == v);
    }
    if in_part(sv, ps, v) {
        let p = choose|p: int| 0 <= p < n_p(sv) && #[trigger] pk(sv)[p] as int == v && pmatch(sv, ps, p);
        assert(f(p));
        let t = choose|t: int| 0 <= t < rf.len() && #[trigger] rf[t] == p;
        assert(ks[t] == v);
    }
}

// ------------------------------------------------------------------------------------------------ match-all patterns

/// Every token of `p[j..]` is `%`: the text from any position matches.
proof fn lemma_all_any(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int)
    requires
        0 <= i <= t.len(), 0 <= j <= p.len(), forall|k: int| j <= k < p.len() ==> #[trigger] p[k] is Any,
        i < t.len() ==> j < p.len(),
    ensures like_std(t, p, i, j),
    decreases (t.len() - i) + (p.len() - j),
{
    if j >= p.len() {
    } else if i < t.len() {
        lemma_all_any(t, p, i + 1, j);
    } else {
        lemma_all_any(t, p, i, j + 1);
    }
}

/// Whether `$1` is one or more `%` only: then every part name matches and no `LIKE` raises.
pub fn match_all(pat: &[u8], Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: bool)
    requires pat@ == pat_of(ps),
    ensures r ==> likes_ok(sv, ps) && forall|p: int| 0 <= p < n_p(sv) ==> #[trigger] pmatch(sv, ps, p),
{
    let pv = copy_bytes(pat, 0, pat.len());
    proof { assert(pat@.subrange(0, pat@.len() as int) =~= pat@); }
    let pc = chars_exec(&pv);
    let mut ev: Vec<u8> = Vec::new();
    ev.push(92u8);
    proof { assert(ev@ =~= backslash()); }
    let esc = Some(ev);
    let toks = like_tokens_exec(&pc, &esc);
    let ghost tk = view_toks(toks@);
    let m = toks.len();
    if m == 0 {
        return false;
    }
    let mut j: usize = 0;
    while j < m
        invariant j <= m, m == toks@.len(), tk == view_toks(toks@), forall|k: int| 0 <= k < j ==> #[trigger] tk[k] is Any,
        decreases m - j,
    {
        match &toks[j] {
            ETok::Any => {},
            _ => { return false; },
        }
        proof { assert(tk[j as int] == view_tok(toks@[j as int])); }
        j = j + 1;
    }
    proof {
        assert(tk == like_tokens(chars(pat_of(ps)), Some(backslash()), 0));
        assert forall|k: int| 0 <= k < tk.len() implies !(#[trigger] tk[k] is Dangling) by {
            assert(tk[k] is Any);
        }
        assert(no_dangling(tk));
        assert forall|p: int| 0 <= p < n_p(sv) implies like_ok(#[trigger] pname(sv, p), pat_of(ps)) by {
            lemma_pmatch_general(sv, ps, tk, p);
        }
        assert forall|p: int| 0 <= p < n_p(sv) implies #[trigger] pmatch(sv, ps, p) by {
            lemma_pmatch_general(sv, ps, tk, p);
            lemma_all_any(chars(pname(sv, p)), tk, 0, 0);
        }
    }
    true
}

/// The keys of all part rows.
pub fn all_part_keys(c: &Cols, Ghost(sv): Ghost<StoresView>) -> (keys: Vec<i64>)
    requires cols_ok(*c, sv),
    ensures keys@ == pk(sv),
{
    let np = c.np;
    let mut keys: Vec<i64> = Vec::with_capacity(np);
    let mut i: usize = 0;
    while i < np
        invariant cols_ok(*c, sv), np == c.np, i <= np, keys@ == pk(sv).subrange(0, i as int),
        decreases np - i,
    {
        keys.push(c.pkey[i]);
        i = i + 1;
        proof { assert(keys@ =~= pk(sv).subrange(0, i as int)); }
    }
    proof { assert(pk(sv).subrange(0, np as int) =~= pk(sv)); }
    keys
}

// ------------------------------------------------------------------------------------------------ the fast path

/// One task of the fast part pass: the part rows `lo..hi`.
pub struct PartTask {
    pub pkey: &'static [i64],
    pub pname: Text,
    pub np: usize,
    pub lit: Arc<Vec<u8>>,
    pub k: usize,
    pub lo: usize,
    pub hi: usize,
    pub src: Option<NamedSrc>,
    pub slo: usize,
    pub shi: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

/// The supplier share of a task: its named supplier rows when it has a source.
pub open spec fn share_pre(src: Option<NamedSrc>, slo: usize, shi: usize, sv: StoresView, ps: Seq<Literal>) -> bool {
    src matches Some(x) ==> nsrc_ok(x, sv, ps) && slo <= shi <= x.ns
}

pub open spec fn share_post(src: Option<NamedSrc>, slo: usize, shi: usize, sv: StoresView, ps: Seq<Literal>, out: PassOut) -> bool {
    src is Some ==> srows_ok(out.1.0@, out.1.1@, sv, ps, slo as int, shi as int)
}

/// The named supplier rows of a task's share (none without a source).
fn share_rows(src: &Option<NamedSrc>, slo: usize, shi: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: (Vec<usize>, Vec<i64>))
    requires share_pre(*src, slo, shi, sv, ps),
    ensures src is Some ==> srows_ok(r.0@, r.1@, sv, ps, slo as int, shi as int),
{
    match src {
        Some(x) => named_range(x, slo, shi, Ghost(sv), Ghost(ps)),
        None => (Vec::new(), Vec::new()),
    }
}

impl WorkerTask for PartTask {
    type Output = PassOut;

    open spec fn pre(&self) -> bool {
        &&& self.pkey@ == pk(self.sv@) && self.np as int == n_p(self.sv@) && self.pkey@.len() == n_p(self.sv@)
        &&& text_ok(self.pname, pname_col(self.sv@), n_p(self.sv@) as int)
        &&& prefix_pattern(pat_of(self.ps@)) && (*self.lit)@ == prefix_lit(pat_of(self.ps@)) && self.k == (*self.lit)@.len()
        &&& self.lo <= self.hi <= self.np
        &&& share_pre(self.src, self.slo, self.shi, self.sv@, self.ps@)
    }

    open spec fn post(&self, out: PassOut) -> bool {
        &&& keys_out(out.0.0@, out.0.1 as int, pkeys(self.sv@, self.ps@, self.lo as int, self.hi as int))
        &&& share_post(self.src, self.slo, self.shi, self.sv@, self.ps@, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: PassOut) {
        let PartTask { pkey, pname, np, lit, k, lo, hi, src, slo, shi, sv, ps } = self;
        let nr = share_rows(&src, slo, shi, sv, ps);
        let ghost sv = sv@;
        let ghost ps = ps@;
        let litv: &Vec<u8> = &*lit;
        let mut out: Vec<i64> = Vec::new();
        let mut n: usize = 0;
        let mut r = lo;
        while r < hi
            invariant
                pkey@ == pk(sv), np as int == n_p(sv), pkey@.len() == n_p(sv),
                text_ok(pname, pname_col(sv), n_p(sv) as int),
                prefix_pattern(pat_of(ps)), litv@ == prefix_lit(pat_of(ps)), k == litv@.len(),
                lo <= r <= hi <= np, out@.len() == n, n <= r - lo,
                keys_out(out@, n as int, pkeys(sv, ps, lo as int, r as int)),
            decreases hi - r,
        {
            let (s, e) = text_range(pname, r, Ghost(pname_col(sv)), Ghost(n_p(sv) as int));
            let m = prefix_match_at(pname.bytes, pname.blen, s, e, litv, k);
            proof {
                lemma_pmatch_prefix(sv, ps, r as int);
                lemma_pkeys_step(sv, ps, lo as int, r as int);
            }
            if m {
                out.push(pkey[r]);
                n = n + 1;
            }
            r = r + 1;
        }
        ((out, n), nr)
    }
}

/// The part pass's task count: one in a serial call; else about one task per 2^13 part rows, at least one and at
/// most four per worker, so that names of uneven length or match cost balance over the threads.
pub fn part_tasks(np: usize, workers: usize) -> (nt: usize)
    requires 1 <= workers <= MAX_WORKERS,
    ensures 1 <= nt <= 4 * MAX_WORKERS,
{
    if workers <= 1 {
        return 1;
    }
    let a = np / 8192;
    let most = 4 * workers;
    if a > most { most } else if a < workers { workers } else { a }
}

/// The keys of all matching part rows for a prefix pattern, by `ntasks` parallel tasks; with a source, the tasks
/// also find the named supplier rows of their share of the suppliers (one dispatch for both).
pub fn part_keys_fast(c: &Cols, lit: Vec<u8>, nsrc: &Option<NamedSrc>, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<(PKeys, Option<Named>), WorkerFailure>)
    requires
        cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS,
        prefix_pattern(pat_of(ps)), lit@ == prefix_lit(pat_of(ps)),
        nsrc matches Some(x) ==> nsrc_ok(*x, sv, ps),
    ensures r matches Ok((pk, fro)) ==> pk_ok(pk, sv, ps) && (fro matches Some(nm) ==> named_ok(nm, sv, ps)),
{
    let np = c.np;
    let ns = c.ns;
    let ntasks = part_tasks(np, workers);
    let k = lit.len();
    let lit_a = Arc::new(lit);
    let mut tasks: Vec<PartTask> = Vec::new();
    let mut t: usize = 0;
    while t < ntasks
        invariant
            cols_ok(*c, sv), np == c.np, 1 <= ntasks <= 4 * MAX_WORKERS, t <= ntasks, tasks@.len() == t,
            prefix_pattern(pat_of(ps)), (*lit_a)@ == prefix_lit(pat_of(ps)), k == (*lit_a)@.len(),
            ns == c.ns, nsrc matches Some(x) ==> nsrc_ok(*x, sv, ps),
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre()
                && tasks@[i].lo as int == split(np as int, ntasks as int, i) && tasks@[i].hi as int == split(np as int, ntasks as int, i + 1)
                && tasks@[i].slo as int == split(ns as int, ntasks as int, i) && tasks@[i].shi as int == split(ns as int, ntasks as int, i + 1)
                && (tasks@[i].src is Some) == (nsrc is Some)
                && tasks@[i].sv@ == sv && tasks@[i].ps@ == ps,
        decreases ntasks - t,
    {
        let lo = split_exec(np, ntasks, t);
        let hi = split_exec(np, ntasks, t + 1);
        proof { lemma_split(np as int, ntasks as int, t as int, t as int + 1); }
        let slo = split_exec(ns, ntasks, t);
        let shi = split_exec(ns, ntasks, t + 1);
        proof { lemma_split(ns as int, ntasks as int, t as int, t as int + 1); }
        let src = match nsrc { Some(x) => Some(nsrc_share(x)), None => None };
        let task = PartTask {
            pkey: c.pkey, pname: c.pname, np, lit: lit_a.clone(), k, lo, hi, src, slo, shi,
            sv: Ghost(sv), ps: Ghost(ps),
        };
        tasks.push(task);
        t = t + 1;
    }
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost tasks_v = tasks@;
    proof {
        assert forall|j: int| 0 <= j < ntasks implies keys_out(#[trigger] outs@[j].0.0@, outs@[j].0.1 as int,
            pkeys(sv, ps, split(np as int, ntasks as int, j), split(np as int, ntasks as int, j + 1))) by {
            assert(tasks_v[j].post(outs@[j]));
        }
    }
    let ghost sh = tasks_v.map_values(|x: PartTask| (x.src, x.slo, x.shi));
    proof {
        assert forall|j: int| 0 <= j < ntasks implies share_post((#[trigger] sh[j]).0, sh[j].1, sh[j].2, sv, ps, outs@[j])
            && sh[j].1 as int == split(ns as int, ntasks as int, j) && sh[j].2 as int == split(ns as int, ntasks as int, j + 1)
            && (sh[j].0 is Some) == (*nsrc is Some) by {
            assert(tasks_v[j].post(outs@[j]));
        }
    }
    let outs_a = Arc::new(outs);
    let fro = join_shares(&outs_a, nsrc, ns, ntasks, Ghost(sv), Ghost(ps), Ghost(sh));
    let pk = part_keys_of(outs_a, np, ntasks, Ghost(sv), Ghost(ps));
    Ok((pk, fro))
}

/// The named supplier rows of the tasks' shares, joined (`None` without a source).
fn join_shares(outs_a: &Arc<Vec<PassOut>>, nsrc: &Option<NamedSrc>, ns: usize, nt: usize, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>, Ghost(sh): Ghost<Seq<(Option<NamedSrc>, usize, usize)>>) -> (fro: Option<Named>)
    requires
        (**outs_a)@.len() == nt, sh.len() == nt, nt >= 1, ns as int == n_s(sv),
        forall|j: int| 0 <= j < nt ==> share_post((#[trigger] sh[j]).0, sh[j].1, sh[j].2, sv, ps, (**outs_a)@[j])
            && sh[j].1 as int == split(ns as int, nt as int, j) && sh[j].2 as int == split(ns as int, nt as int, j + 1)
            && (sh[j].0 is Some) == (*nsrc is Some),
    ensures fro matches Some(nm) ==> named_ok(nm, sv, ps),
{
    let ghost outs = (**outs_a)@;
    match nsrc {
        Some(_) => {
            proof {
                assert forall|j: int| 0 <= j < nt implies srows_ok(#[trigger] outs[j].1.0@, outs[j].1.1@, sv, ps,
                    split(ns as int, nt as int, j), split(ns as int, nt as int, j + 1)) by {
                    assert(share_post(sh[j].0, sh[j].1, sh[j].2, sv, ps, outs[j]));
                }
            }
            // the pieces as they are: no join
            Some(Named { outs: outs_a.clone(), nt, ns })
        },
        None => None,
    }
}

/// The task outputs joined in task order: the keys of all matching rows.
pub fn join_keys(outs: &Vec<PassOut>, np: usize, ntasks: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (keys: Vec<i64>)
    requires
        outs@.len() == ntasks, ntasks >= 1, np as int == n_p(sv),
        forall|j: int| 0 <= j < ntasks ==> keys_out(#[trigger] outs@[j].0.0@, outs@[j].0.1 as int,
            pkeys(sv, ps, split(np as int, ntasks as int, j), split(np as int, ntasks as int, j + 1))),
    ensures keys_out(keys@, keys@.len() as int, pkeys(sv, ps, 0, n_p(sv) as int)),
{
    // the exact total, so the list is allocated once
    let mut tot: usize = 0;
    let mut i: usize = 0;
    while i < ntasks
        invariant outs@.len() == ntasks, i <= ntasks, tot <= np,
        decreases ntasks - i,
    {
        let k = outs[i].0.1;
        tot = if k <= np - tot { tot + k } else { np };
        i = i + 1;
    }
    let mut keys: Vec<i64> = Vec::with_capacity(tot);
    let mut i: usize = 0;
    proof { lemma_split(np as int, ntasks as int, 0, 0); }
    while i < ntasks
        invariant
            outs@.len() == ntasks, i <= ntasks, ntasks >= 1, np as int == n_p(sv),
            forall|j: int| 0 <= j < ntasks ==> keys_out(#[trigger] outs@[j].0.0@, outs@[j].0.1 as int,
                pkeys(sv, ps, split(np as int, ntasks as int, j), split(np as int, ntasks as int, j + 1))),
            keys_out(keys@, keys@.len() as int, pkeys(sv, ps, 0, split(np as int, ntasks as int, i as int))),
        decreases ntasks - i,
    {
        let ghost lo = split(np as int, ntasks as int, i as int);
        let ghost hi = split(np as int, ntasks as int, i as int + 1);
        proof {
            lemma_split(np as int, ntasks as int, 0, i as int);
            lemma_split(np as int, ntasks as int, i as int, i as int + 1);
            assert(keys_out(outs@[i as int].0.0@, outs@[i as int].0.1 as int, pkeys(sv, ps, lo, hi)));
        }
        let out = &outs[i].0.0;
        let n = outs[i].0.1;
        let ghost base = keys@;
        proof { assert(n <= out@.len()); }
        append_i64(&mut keys, vstd::slice::slice_subrange(out.as_slice(), 0, n));
        proof {
            lemma_pkeys_concat(sv, ps, 0, lo, hi);
            let all = pkeys(sv, ps, 0, hi);
            assert forall|t: int| 0 <= t < keys@.len() implies #[trigger] keys@[t] as int == all[t] by {
                if t < base.len() {
                    assert(keys@[t] == base[t]);
                } else {
                    assert(keys@[t] == out@[t - base.len()]);
                }
            }
        }
        i = i + 1;
    }
    proof { lemma_split(np as int, ntasks as int, ntasks as int, ntasks as int); }
    keys
}

/// The tasks' key lists: list `j` holds the keys of the matching rows of split `j` of `nt`.
pub open spec fn parts_ok(parts: Seq<PassOut>, nt: int, np: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& parts.len() == nt && nt >= 1 && np == n_p(sv)
    &&& forall|j: int| 0 <= j < nt ==> keys_out(#[trigger] parts[j].0.0@, parts[j].0.1 as int,
            pkeys(sv, ps, split(np, nt, j), split(np, nt, j + 1)))
}

/// The matching part keys: their bitmap built straight from the tasks' lists (`kb`, the lists kept in `parts`), or,
/// when the keys are not dense, the joined list (`keys`).
pub struct PKeys {
    pub keys: Vec<i64>,
    pub kb: Option<KeyBits>,
    pub parts: Arc<Vec<PassOut>>,
    pub nt: usize,
    pub np: usize,
    pub sample: Vec<i64>,
}

pub open spec fn pk_ok(p: PKeys, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& p.kb is None ==> keys_out(p.keys@, p.keys@.len() as int, pkeys(sv, ps, 0, n_p(sv) as int))
    &&& p.kb matches Some(kb) ==> kb_ok(kb, pkeys(sv, ps, 0, n_p(sv) as int)) && kb.dense
        && parts_ok((*p.parts)@, p.nt as int, p.np as int, sv, ps)
}

/// The matching keys of the parts `0..` up to task `t`'s list, and that list's place in all of them.
proof fn lemma_part_at(parts: Seq<PassOut>, nt: int, np: int, sv: StoresView, ps: Seq<Literal>, t: int)
    requires parts_ok(parts, nt, np, sv, ps), 0 <= t < nt,
    ensures
        pkeys(sv, ps, 0, split(np, nt, t)).len() + parts[t].0.1 as int == pkeys(sv, ps, 0, split(np, nt, t + 1)).len(),
        pkeys(sv, ps, 0, split(np, nt, t + 1)).len() <= pkeys(sv, ps, 0, np).len(),
        forall|d: int| 0 <= d < parts[t].0.1 ==> #[trigger] parts[t].0.0@[d] as int
            == pkeys(sv, ps, 0, np)[pkeys(sv, ps, 0, split(np, nt, t)).len() + d],
{
    let lo = split(np, nt, t);
    let hi = split(np, nt, t + 1);
    lemma_split(np, nt, 0, t);
    lemma_split(np, nt, t, t + 1);
    lemma_split(np, nt, t + 1, nt);
    lemma_pkeys_concat(sv, ps, 0, lo, hi);
    lemma_pkeys_concat(sv, ps, 0, hi, np);
    assert(keys_out(parts[t].0.0@, parts[t].0.1 as int, pkeys(sv, ps, lo, hi)));
    let a = pkeys(sv, ps, 0, lo);
    let b = pkeys(sv, ps, lo, hi);
    let all = pkeys(sv, ps, 0, np);
    assert forall|d: int| 0 <= d < parts[t].0.1 implies #[trigger] parts[t].0.0@[d] as int == all[a.len() + d] by {
        assert((a + b)[a.len() + d] == b[d]);
        assert(all[a.len() + d] == pkeys(sv, ps, 0, hi)[a.len() + d]);
    }
}

/// The bitmap of the matching part keys straight from the tasks' lists, as `keys::build_dense` builds it from one
/// list: when their span `[kmin, kmax]` needs at most `dlim` bits (and fits 2^32 bits). `None` otherwise, and when
/// no part matches; the caller then joins the lists. No list is copied: the cost is two passes over the keys.
pub fn dense_parts(parts: &Vec<PassOut>, np: usize, nt: usize, dlim: u64, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: Option<KeyBits>)
    requires parts_ok(parts@, nt as int, np as int, sv, ps),
    ensures r matches Some(kb) ==> kb_ok(kb, pkeys(sv, ps, 0, np as int)) && kb.dense,
{
    let ghost all = pkeys(sv, ps, 0, np as int);
    // the least and greatest key
    let mut any = false;
    let mut kmin: i64 = 0;
    let mut kmax: i64 = 0;
    let ghost mut x: int = 0;
    let mut t: usize = 0;
    proof { lemma_split(np as int, nt as int, 0, 0); }
    while t < nt
        invariant
            parts_ok(parts@, nt as int, np as int, sv, ps), all == pkeys(sv, ps, 0, np as int), t <= nt,
            x == pkeys(sv, ps, 0, split(np as int, nt as int, t as int)).len(), x <= all.len(), kmin <= kmax,
            any ==> forall|y: int| 0 <= y < x ==> kmin as int <= #[trigger] all[y] <= kmax as int,
            !any ==> x == 0,
        decreases nt - t,
    {
        proof { lemma_part_at(parts@, nt as int, np as int, sv, ps, t as int); }
        let out = &parts[t].0.0;
        let n = parts[t].0.1;
        let ghost x0 = x;
        let mut i: usize = 0;
        while i < n
            invariant
                parts_ok(parts@, nt as int, np as int, sv, ps), all == pkeys(sv, ps, 0, np as int), t < nt,
                out@ == parts@[t as int].0.0@, n == parts@[t as int].0.1, n <= out@.len(), i <= n, kmin <= kmax,
                x0 + n <= all.len(), x == x0 + i,
                forall|d: int| 0 <= d < n ==> #[trigger] out@[d] as int == all[x0 + d],
                any ==> forall|y: int| 0 <= y < x ==> kmin as int <= #[trigger] all[y] <= kmax as int,
                !any ==> x == 0,
            decreases n - i,
        {
            let v = out[i];
            proof { assert(v as int == all[x0 + i]); }
            if !any {
                kmin = v;
                kmax = v;
                any = true;
            } else {
                if v < kmin { kmin = v; }
                if v > kmax { kmax = v; }
            }
            proof { x = x + 1; }
            i = i + 1;
        }
        t = t + 1;
    }
    proof {
        lemma_split(np as int, nt as int, nt as int, nt as int);
        assert(x == all.len());
    }
    if !any {
        return None;
    }
    let span_i: i128 = (kmax as i128) - (kmin as i128) + 1;
    if !(span_i <= dlim as i128 && span_i <= 0xFFFF_FF00) {
        return None;
    }
    // the bitmap and its coarse bitmap, as `build_dense`
    let d = (kmax as i128 - kmin as i128) as u64;
    let nw = (d / 64 + 1) as usize;
    let mut cs: u64 = 0;
    while cs < 40 && (d >> cs) >= 0x40_0000
        invariant cs <= 40,
        decreases 40 - cs,
    {
        cs = cs + 1;
    }
    let dc = d >> cs;
    proof { assert(dc <= d) by (bit_vector) requires dc == d >> cs; }
    let ncw = (dc / 64 + 1) as usize;
    let mut bits = zero_words(nw);
    let mut coarse = zero_words(if cs == 0 { 0 } else { ncw });
    let ghost base = kmin as int;
    proof { x = 0; }
    let mut t: usize = 0;
    while t < nt
        invariant
            parts_ok(parts@, nt as int, np as int, sv, ps), all == pkeys(sv, ps, 0, np as int), t <= nt,
            x == pkeys(sv, ps, 0, split(np as int, nt as int, t as int)).len(), x <= all.len(),
            kmin <= kmax, d as int == kmax - kmin, nw == d / 64 + 1, cs <= 40, ncw as int == (d >> cs) / 64 + 1,
            d <= 0xFFFF_FF00, base == kmin as int,
            forall|y: int| 0 <= y < all.len() ==> kmin as int <= #[trigger] all[y] <= kmax as int,
            bits@.len() == nw, cs > 0 ==> coarse@.len() == ncw,
            forall|w: int| #[trigger] wbit(bits@, w) == all.subrange(0, x).contains(w + base),
            cs > 0 ==> forall|w: int| #[trigger] wbit(bits@, w) ==> wbit(coarse@, ((w as u64) >> cs) as int),
        decreases nt - t,
    {
        proof { lemma_part_at(parts@, nt as int, np as int, sv, ps, t as int); }
        let out = &parts[t].0.0;
        let n = parts[t].0.1;
        let ghost x0 = x;
        let mut i: usize = 0;
        while i < n
            invariant
                parts_ok(parts@, nt as int, np as int, sv, ps), all == pkeys(sv, ps, 0, np as int), t < nt,
                out@ == parts@[t as int].0.0@, n == parts@[t as int].0.1, n <= out@.len(), i <= n,
                0 <= x0, x0 + n <= all.len(), x == x0 + i,
                forall|e: int| 0 <= e < n ==> #[trigger] out@[e] as int == all[x0 + e],
                kmin <= kmax, d as int == kmax - kmin, nw == d / 64 + 1, cs <= 40, ncw as int == (d >> cs) / 64 + 1,
                d <= 0xFFFF_FF00, base == kmin as int,
                forall|y: int| 0 <= y < all.len() ==> kmin as int <= #[trigger] all[y] <= kmax as int,
                bits@.len() == nw, cs > 0 ==> coarse@.len() == ncw,
                forall|w: int| #[trigger] wbit(bits@, w) == all.subrange(0, x).contains(w + base),
                cs > 0 ==> forall|w: int| #[trigger] wbit(bits@, w) ==> wbit(coarse@, ((w as u64) >> cs) as int),
            decreases n - i,
        {
            let v = out[i];
            proof { assert(v as int == all[x0 + i]); assert(kmin as int <= all[x0 + i] <= kmax as int); }
            let u = key_off(v, kmin);
            proof {
                assert(0 <= v - kmin <= d);
                lemma_word_pos(u);
            }
            let ghost before = bits@;
            let ghost cbefore = coarse@;
            wbit_set(&mut bits, u);
            let c = u >> cs;
            proof {
                assert(u <= d);
                assert(c <= (d >> cs)) by (bit_vector) requires c == u >> cs, u <= d;
                assert((c as int) / 64 < ncw);
            }
            if cs > 0 {
                wbit_set(&mut coarse, c);
            }
            proof {
                assert(all[x] == v as int);
                assert forall|w: int| #[trigger] wbit(bits@, w) == all.subrange(0, x + 1).contains(w + base) by {
                    lemma_contains_push(all, x, w + base);
                }
                if cs > 0 {
                    assert forall|w: int| #[trigger] wbit(bits@, w) implies wbit(coarse@, ((w as u64) >> cs) as int) by {
                        if w != u as int {
                            assert(wbit(before, w));
                            assert(wbit(cbefore, ((w as u64) >> cs) as int));
                        }
                    }
                }
                x = x + 1;
            }
            i = i + 1;
        }
        t = t + 1;
    }
    proof {
        lemma_split(np as int, nt as int, nt as int, nt as int);
        assert(x == all.len());
        assert(all.subrange(0, x) =~= all);
    }
    if cs == 0 {
        coarse = bits.clone();
        proof {
            assert(coarse@ == bits@);
            assert(d >> 0u64 == d) by (bit_vector);
            assert forall|w: int| #[trigger] wbit(bits@, w) implies wbit(coarse@, ((w as u64) >> cs) as int) by {
                let wu = w as u64;
                assert(wu >> 0u64 == wu) by (bit_vector);
                assert(0 <= w && w / 64 < nw);
                assert((w as u64) as int == w);
            }
        }
    }
    let span = (nw as u64) * 64;
    let kb = KeyBits {
        dense: true, base: kmin, span, cs, bits, nw, coarse, ncw, cmask: 0,
        hkeys: Vec::new(), hg: Vec::new(), hx: Hidx { perm: Vec::new(), start: Vec::new(), fill: Vec::new(), ng: 0 }, gmask: 0,
        sorted: false, ord: Vec::new(), cmul: MIX_C, gmul: MIX_G,
    };
    proof {
        assert forall|v: int| #[trigger] all.contains(v) == (in_span(kb, v) && wbit(kb.bits@, v - kb.base as int)) by {
            if all.contains(v) {
                let y = choose|y: int| 0 <= y < all.len() && all[y] == v;
                assert(kmin as int <= all[y] <= kmax as int);
            }
            assert(wbit(bits@, v - base) == all.contains(v - base + base));
        }
        assert forall|v: int| #[trigger] all.contains(v) implies coarse_hit(kb, v) by {
            assert(wbit(bits@, v - base));
        }
    }
    Some(kb)
}

/// About 4096 evenly spaced keys of the tasks' lists (all of them when fewer), for the bucket multiplier's sample.
fn sample_parts(parts: &Vec<PassOut>, nt: usize) -> (r: Vec<i64>)
    requires nt <= parts@.len(),
{
    let mut tot: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant nt <= parts@.len(), t <= nt,
        decreases nt - t,
    {
        let k = parts[t].0.1;
        tot = if k <= usize::MAX - tot { tot + k } else { usize::MAX };
        t = t + 1;
    }
    let step: usize = if tot <= 4096 { 1 } else { tot / 4096 };
    let mut r: Vec<i64> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant nt <= parts@.len(), t <= nt, step >= 1,
        decreases nt - t,
    {
        let out = &parts[t].0.0;
        let n = if parts[t].0.1 <= out.len() { parts[t].0.1 } else { out.len() };
        let mut i: usize = 0;
        while i < n
            invariant n <= out@.len(), step >= 1, i <= n,
            decreases n - i,
        {
            r.push(out[i]);
            i = if step <= n - i { i + step } else { n };
        }
        t = t + 1;
    }
    r
}

/// The keys of the tasks' lists: their bitmap from the lists when dense, else the joined list.
fn part_keys_of(parts: Arc<Vec<PassOut>>, np: usize, nt: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: PKeys)
    requires parts_ok((*parts)@, nt as int, np as int, sv, ps),
    ensures pk_ok(r, sv, ps),
{
    let dlim: u64 = if np as u64 <= 0x0100_0000_0000 { 64 * (np as u64) + 0x1_0000 } else { 0x1_0000_0000 };
    match dense_parts(&*parts, np, nt, dlim, Ghost(sv), Ghost(ps)) {
        Some(kb) => {
            let sample = sample_parts(&*parts, nt);
            PKeys { keys: Vec::new(), kb: Some(kb), parts, nt, np, sample }
        },
        None => {
            let keys = join_keys(&*parts, np, nt, Ghost(sv), Ghost(ps));
            PKeys { keys, kb: None, parts: Arc::new(Vec::new()), nt: 0, np: 0, sample: Vec::new() }
        },
    }
}

/// One task of the parallel general part pass (a pattern without a dangling escape, as byte tokens): the part rows
/// `lo..hi`. A name without the bytes of the longest literal run does not match; under `%run%` the run found at
/// character boundaries matches; else an ASCII name by `greedy_match`, another name by `greedy_match` on its proxy text
/// (one-byte ASCII literals) or by the verified `LIKE`.
pub struct GenTask {
    pub pkey: &'static [i64],
    pub pname: Text,
    pub np: usize,
    pub kind: Arc<Vec<u8>>,
    pub byte: Arc<Vec<u8>>,
    pub m: usize,
    pub pat: Arc<Vec<u8>>,
    pub toks: Ghost<Seq<LikeTok>>,
    pub ra: usize,
    pub rb: Arc<Vec<u8>>,
    pub pb: Arc<Vec<u8>>,
    pub cm: bool,
    pub lo: usize,
    pub hi: usize,
    pub src: Option<NamedSrc>,
    pub slo: usize,
    pub shi: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

/// The general pattern facts of a task.
pub open spec fn gen_ok(kind: Seq<u8>, byte: Seq<u8>, m: int, pat: Seq<u8>, toks: Seq<LikeTok>, ps: Seq<Literal>) -> bool {
    &&& btoks_ok(kind, byte, m, toks) && m < usize::MAX
    &&& toks == like_tokens(chars(pat_of(ps)), Some(backslash()), 0) && no_dangling(toks) && pat == pat_of(ps)
}

/// A name's match under a general pattern.
proof fn lemma_pmatch_general(sv: StoresView, ps: Seq<Literal>, toks: Seq<LikeTok>, p: int)
    requires toks == like_tokens(chars(pat_of(ps)), Some(backslash()), 0), no_dangling(toks),
    ensures
        pmatch(sv, ps, p) == like_std(chars(pname(sv, p)), toks, 0, 0),
        like_ok(pname(sv, p), pat_of(ps)),
        like_res(pname(sv, p), pat_of(ps)) == Ok::<Val, SqlError>(Val::Bool(like_std(chars(pname(sv, p)), toks, 0, 0))),
{
    assert(esc() =~= backslash());
    lemma_like_general(pname(sv, p), pat_of(ps), toks);
}

/// An ASCII text in which the literal run does not occur does not match.
proof fn lemma_run_absent(b: Seq<u8>, s: int, e: int, toks: Seq<LikeTok>, kind: Seq<u8>, byte: Seq<u8>, m: int, ra: int, rb: Seq<u8>)
    requires
        0 <= s <= e <= b.len(), btoks_ok(kind, byte, m, toks), run_ok(kind, byte, m, ra, rb), rb.len() > 0, 0 <= ra,
        !exists|x: int| s <= x && x + rb.len() <= e && #[trigger] occurs_at(b, rb, x),
    ensures !like_std(asc(b.subrange(s, e)), toks, 0, 0),
{
    let t = asc(b.subrange(s, e));
    let run = Seq::new(rb.len(), |d: int| seq![rb[d]]);
    if like_std(t, toks, 0, 0) {
        assert forall|d: int| 0 <= d < run.len() implies toks[ra + d] == LikeTok::Lit(#[trigger] run[d]) by {
            assert(0 <= d < rb.len());
            assert(run_ok(kind, byte, m, ra, rb));
            assert(ra + rb.len() <= m);
            assert(byte[ra + d] == rb[d]);
            assert(kind[ra + d] == 0);
            match toks[ra + d] {
                LikeTok::Lit(c) => { assert(c == seq![byte[ra + d]]); },
                _ => {},
            }
        }
        lemma_run_needed(t, toks, run, ra, 0, 0);
        let x = choose|x: int| 0 <= x && x + run.len() <= t.len() && #[trigger] chars_at(t, run, x);
        assert(occurs_at(b, rb, s + x)) by {
            assert forall|d: int| 0 <= d < rb.len() implies b[s + x + d] == #[trigger] rb[d] by {
                assert(t[x + d] == run[d]);
                assert(t[x + d] == seq![b.subrange(s, e)[x + d]]);
                assert(seq![b[s + x + d]][0] == seq![rb[d]][0]);
            }
        }
    }
}

impl WorkerTask for GenTask {
    type Output = PassOut;

    open spec fn pre(&self) -> bool {
        &&& self.pkey@ == pk(self.sv@) && self.np as int == n_p(self.sv@) && self.pkey@.len() == n_p(self.sv@)
        &&& text_ok(self.pname, pname_col(self.sv@), n_p(self.sv@) as int)
        &&& gen_ok((*self.kind)@, (*self.byte)@, self.m as int, (*self.pat)@, self.toks@, self.ps@)
        &&& run_ok((*self.kind)@, (*self.byte)@, self.m as int, self.ra as int, (*self.rb)@)
        &&& prun_ok(self.toks@, (*self.pb)@)
        &&& self.cm == contains_shape((*self.kind)@, self.m as int, self.ra as int, (*self.rb)@.len() as int)
        &&& self.cm ==> (*self.pb)@ == (*self.rb)@
        &&& self.lo <= self.hi <= self.np
        &&& share_pre(self.src, self.slo, self.shi, self.sv@, self.ps@)
    }

    open spec fn post(&self, out: PassOut) -> bool {
        &&& keys_out(out.0.0@, out.0.1 as int, pkeys(self.sv@, self.ps@, self.lo as int, self.hi as int))
        &&& share_post(self.src, self.slo, self.shi, self.sv@, self.ps@, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: PassOut) {
        let GenTask { pkey, pname, np, kind, byte, m, pat, toks, ra, rb, pb, cm, lo, hi, src, slo, shi, sv, ps } = self;
        let nr = share_rows(&src, slo, shi, sv, ps);
        let ghost sv = sv@;
        let ghost ps = ps@;
        let ghost toks = toks@;
        let kv: &Vec<u8> = &*kind;
        let bv: &Vec<u8> = &*byte;
        let pv: &Vec<u8> = &*pat;
        let rbv: &Vec<u8> = &*rb;
        let rl = rbv.len();
        let pbv: &Vec<u8> = &*pb;
        let pl = pbv.len();
        // non-ASCII names are matched through their proxy text when every literal is one ASCII byte
        let la = lits_ascii_exec(kv, bv, m);
        let need = need_of(kv, m, Ghost(bv@), Ghost(toks));
        let mut qb: Vec<u8> = Vec::new();
        let pat_v = EVal::Text(copy_bytes(pv.as_slice(), 0, pv.len()));
        let mut esc_bytes: Vec<u8> = Vec::new();
        esc_bytes.push(92u8);
        let esc_v = EVal::Text(esc_bytes);
        proof {
            assert(pv@.subrange(0, pv@.len() as int) =~= pv@);
            assert(esc_bytes@ =~= esc());
        }
        let mut out: Vec<i64> = Vec::new();
        let mut n: usize = 0;
        let mut r = lo;
        // the run's next occurrence in the bytes of the rows `lo..hi` (end `be`), searched once over those bytes
        // rather than name by name: `hit` is the first occurrence from `hq` on, `hq` at most the current row's start;
        // a row whose bytes end before `hit` ends cannot hold the run
        let ghost tv = pname_col(sv);
        let be: usize = if lo < hi {
            let (_s, e) = text_range(pname, hi - 1, Ghost(tv), Ghost(n_p(sv) as int));
            e
        } else { 0 };
        let mut hq: usize = 0;
        let mut hit: Option<usize> = None;
        if lo < hi && pl > 0 {
            let (s0, _e) = text_range(pname, lo, Ghost(tv), Ghost(n_p(sv) as int));
            proof { crate::agent::out::lemma_offs_mono(tv, n_p(sv) as int, lo as int, hi as int); }
            hq = s0;
            hit = find_sub_w(pname.bytes, s0, be, pbv);
        }
        while r < hi
            invariant
                pkey@ == pk(sv), np as int == n_p(sv), pkey@.len() == n_p(sv),
                text_ok(pname, pname_col(sv), n_p(sv) as int), tv == pname_col(sv),
                lo < hi ==> be as int == tv.offsets[hi as int],
                pl > 0 && r < hi ==> hq as int <= tv.offsets[r as int],
                pl > 0 ==> match hit {
                    Some(x) => hq <= x && x + pl <= be && occurs_at(pname.bytes@, pbv@, x as int)
                        && forall|y: int| hq <= y < x ==> !#[trigger] occurs_at(pname.bytes@, pbv@, y),
                    None => forall|y: int| hq <= y && y + pl <= be ==> !#[trigger] occurs_at(pname.bytes@, pbv@, y),
                },
                gen_ok(kv@, bv@, m as int, pv@, toks, ps),
                run_ok(kv@, bv@, m as int, ra as int, rbv@), rl == rbv@.len(),
                pat_v@ == Val::Text(pat_of(ps)), esc_v@ == Val::Text(esc()),
                lo <= r <= hi <= np, out@.len() == n, n <= r - lo, la == lits_ascii(kv@, bv@, m as int), need_ok(need@, toks, m as int), pl == pbv@.len(), cm == contains_shape(kv@, m as int, ra as int, rl as int), cm ==> pbv@ == rbv@, prun_ok(toks, pbv@),
                keys_out(out@, n as int, pkeys(sv, ps, lo as int, r as int)),
            decreases hi - r,
        {
            let (s, e) = text_range(pname, r, Ghost(pname_col(sv)), Ghost(n_p(sv) as int));
            let ghost name = crate::agent::tables::pname(sv, r as int);
            proof { lemma_pmatch_general(sv, ps, toks, r as int); }
            proof {
                crate::agent::out::lemma_offs_mono(tv, n_p(sv) as int, r as int + 1, hi as int);
                crate::agent::out::lemma_offs_mono(tv, n_p(sv) as int, r as int, r as int + 1);
            }
            if pl > 0 {
                match hit {
                    Some(x) => {
                        if x < s {
                            // the occurrence lay in an earlier row: search again from this row
                            hq = s;
                            hit = find_sub_w(pname.bytes, s, be, pbv);
                        }
                    },
                    None => {},
                }
            }
            let fpos: Option<usize> = if pl > 0 {
                match hit {
                    Some(x) => {
                        if x >= s && x + pl <= e {
                            Some(x)
                        } else {
                            proof {
                                assert forall|y: int| s <= y && y + pl <= e implies !#[trigger] occurs_at(pname.bytes@, pbv@, y) by {
                                    assert(hq <= y < x);
                                }
                            }
                            None
                        }
                    },
                    None => {
                        proof {
                            assert forall|y: int| s <= y && y + pl <= e implies !#[trigger] occurs_at(pname.bytes@, pbv@, y) by {
                                assert(hq <= y && y + pl <= be);
                            }
                        }
                        None
                    },
                }
            } else { None };
            let found = pl == 0 || fpos.is_some();
            // '%run%' with an ASCII run: the run found at character boundaries decides, whatever the characters
            let bnd = match fpos {
                Some(w) => cm && la && (w + pl == e || !(0x80u8 <= pname.bytes[w + pl] && pname.bytes[w + pl] < 0xC0u8)),
                None => false,
            };
            let mt = if !found {
                // the longest literal run is not in the name's bytes: no match, whatever its characters
                proof {
                    assert(name == pname.bytes@.subrange(s as int, e as int));
                    if like_std(chars(name), toks, 0, 0) {
                        let (a, k) = choose|a: int, k: int| #[trigger] lrun_at(toks, a, k, pbv@);
                        lemma_run_bytes_any(name, toks, a, k, pbv@);
                        let x = choose|x: int| 0 <= x && x + pbv@.len() <= name.len() && #[trigger] occurs_at(name, pbv@, x);
                        assert(occurs_at(pname.bytes@, pbv@, s + x)) by {
                            assert forall|d: int| 0 <= d < pbv@.len() implies pname.bytes@[s + x + d] == #[trigger] pbv@[d] by {
                                assert(name[x + d] == pbv@[d]);
                            }
                        }
                    }
                }
                false
            } else if bnd {
                proof {
                    assert(name == pname.bytes@.subrange(s as int, e as int));
                    assert(pbv@ == rbv@);
                    lemma_contains_toks(kv@, bv@, m as int, toks, ra as int, rbv@);
                    assert forall|d: int| 0 <= d < rbv@.len() implies #[trigger] rbv@[d] < 0x80u8 by {
                        let rd = rbv@[d];
                        assert(bv@[ra + d] == rd);
                        assert(kv@[ra + d] == 0);
                        assert(kv@[ra + d] != 1 && (kv@[ra + d] == 0 ==> bv@[ra + d] < 0x80u8));
                    }
                    match fpos {
                        Some(w) => {
                            assert(occurs_at(name, rbv@, w - s)) by {
                                assert forall|d: int| 0 <= d < rbv@.len() implies name[w - s + d] == #[trigger] rbv@[d] by {
                                    assert(pname.bytes@[w + d] == rbv@[d]);
                                }
                            }
                            if w + pl < e { assert(name[w - s + pl] == pname.bytes@[w + pl]); }
                            lemma_contains_at(name, toks, rbv@, w - s);
                        },
                        None => {},
                    }
                }
                true
            } else {
                // ASCII? (8 bytes a step, then the last bytes)
                let mut x = s;
                let mut ascii = true;
                while ascii && e - x >= 8
                    invariant s <= x <= e, e <= pname.bytes@.len(), ascii ==> forall|y: int| s <= y < x ==> #[trigger] pname.bytes@[y] < 0x80u8,
                    decreases e - x + (if ascii { 1int } else { 0int }),
                {
                    let w = load8(pname.bytes, x);
                    if w & 0x8080_8080_8080_8080u64 != 0 {
                        ascii = false;
                    } else {
                        proof {
                            assert((w & 0x8080_8080_8080_8080u64 == 0) ==> (w & 0xffu64) < 0x80u64 && ((w >> 8u64) & 0xffu64) < 0x80u64
                                && ((w >> 16u64) & 0xffu64) < 0x80u64 && ((w >> 24u64) & 0xffu64) < 0x80u64
                                && ((w >> 32u64) & 0xffu64) < 0x80u64 && ((w >> 40u64) & 0xffu64) < 0x80u64
                                && ((w >> 48u64) & 0xffu64) < 0x80u64 && ((w >> 56u64) & 0xffu64) < 0x80u64) by (bit_vector);
                            assert forall|y: int| s <= y < x + 8 implies #[trigger] pname.bytes@[y] < 0x80u8 by {
                                if y >= x {
                                    let t = y - x;
                                    if t == 0 {} else if t == 1 {} else if t == 2 {} else if t == 3 {}
                                    else if t == 4 {} else if t == 5 {} else if t == 6 {} else {}
                                }
                            }
                        }
                        x = x + 8;
                    }
                }
                while ascii && x < e
                    invariant s <= x <= e, e <= pname.bytes@.len(), ascii ==> forall|y: int| s <= y < x ==> #[trigger] pname.bytes@[y] < 0x80u8,
                    decreases e - x + (if ascii { 1int } else { 0int }),
                {
                    if pname.bytes[x] >= 0x80u8 {
                        ascii = false;
                    } else {
                        x = x + 1;
                    }
                }
                if ascii {
                    proof {
                        assert(name == pname.bytes@.subrange(s as int, e as int));
                        assert forall|y: int| 0 <= y < name.len() implies #[trigger] name[y] < 0x80u8 by {
                            assert(name[y] == pname.bytes@[s + y]);
                        }
                        lemma_chars_ascii(name);
                        assert(chars(name) =~= asc(name));
                    }
                    if cm {
                        // '%run%': the run found in the name decides
                        proof {
                            lemma_contains_toks(kv@, bv@, m as int, toks, ra as int, rbv@);
                            lemma_contains(name, toks, rbv@);
                            assert(pbv@ == rbv@);
                            match fpos {
                                Some(x) => {
                                    assert(occurs_at(name, rbv@, x - s)) by {
                                        assert forall|d: int| 0 <= d < rbv@.len() implies name[x - s + d] == #[trigger] rbv@[d] by {
                                            assert(pname.bytes@[x + d] == rbv@[d]);
                                        }
                                    }
                                },
                                None => {},
                            }
                        }
                        true
                    } else {
                        greedy_match(pname.bytes, s, e, kv, bv, m, &need, Ghost(toks))
                    }
                } else if la {
                    proxy_of(pname.bytes, s, e, &mut qb);
                    let ql = qb.len();
                    proof {
                        assert(name == pname.bytes@.subrange(s as int, e as int));
                        lemma_like_proxy(chars(name), toks, kv@, bv@, m as int, 0, 0);
                        assert(qb@.subrange(0, ql as int) =~= qb@);
                    }
                    if cm {
                        proof {
                            lemma_contains_toks(kv@, bv@, m as int, toks, ra as int, rbv@);
                            lemma_contains(qb@, toks, rbv@);
                            assert(pbv@ == rbv@);
                        }
                        has_sub_w(qb.as_slice(), 0, ql, pbv)
                    } else {
                        greedy_match(qb.as_slice(), 0, ql, kv, bv, m, &need, Ghost(toks))
                    }
                } else {
                    let nm = EVal::Text(copy_bytes(pname.bytes, s, e));
                    let res = like_value_exec(&nm, &pat_v, &esc_v);
                    proof {
                        assert(nm@ == Val::Text(name));
                        assert(view_result(res) == like_res(name, pat_of(ps)));
                    }
                    match res {
                        Ok(EVal::Bool(b)) => b,
                        _ => {
                            proof { assert(false); }
                            false
                        },
                    }
                }
            };
            proof { lemma_pkeys_step(sv, ps, lo as int, r as int); }
            if mt {
                out.push(pkey[r]);
                n = n + 1;
            }
            r = r + 1;
        }
        ((out, n), nr)
    }
}

/// The keys of all matching part rows for a pattern without a dangling escape, by `workers` parallel tasks
/// (`Ok(None)` for a pattern with a dangling escape: the serial general path then decides, with its error).
pub fn part_keys_par(c: &Cols, pat: &[u8], nsrc: &Option<NamedSrc>, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<Option<(PKeys, Option<Named>)>, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, pat@ == pat_of(ps), nsrc matches Some(x) ==> nsrc_ok(*x, sv, ps),
    ensures r matches Ok(Some((pk, fro))) ==> likes_ok(sv, ps) && pk_ok(pk, sv, ps)
        && (fro matches Some(nm) ==> named_ok(nm, sv, ps)),
{
    let np = c.np;
    let ns = c.ns;
    let pv = copy_bytes(pat, 0, pat.len());
    proof { assert(pat@.subrange(0, pat@.len() as int) =~= pat@); }
    let pc = chars_exec(&pv);
    let mut ev: Vec<u8> = Vec::new();
    ev.push(92u8);
    proof { assert(ev@ =~= backslash()); }
    let esc = Some(ev);
    let toks = like_tokens_exec(&pc, &esc);
    let ghost tk = view_toks(toks@);
    let (kind, byte) = match byte_toks(&toks) { Some(x) => x, None => { return Ok(None); } };
    let m = toks.len();
    if m >= usize::MAX - 1 {
        return Ok(None);
    }
    proof {
        assert(tk == like_tokens(chars(pat_of(ps)), Some(backslash()), 0));
        assert forall|k: int| 0 <= k < tk.len() implies !(#[trigger] tk[k] is Dangling) by {
            assert(btoks_ok(kind@, byte@, m as int, tk));
        }
        assert forall|p: int| 0 <= p < n_p(sv) implies like_ok(#[trigger] pname(sv, p), pat_of(ps)) by {
            lemma_pmatch_general(sv, ps, tk, p);
        }
    }
    let (ra, rb) = literal_run(&kind, &byte, m);
    // pattern '%run%': a name matches exactly when it holds the run; else the prefilter takes the literal run
    // (characters of any length) with the most bytes
    let cm = contains_shape_exec(&kind, m, ra, rb.len());
    let pb = if cm { copy_bytes(rb.as_slice(), 0, rb.len()) } else { literal_run_any(&toks) };
    proof {
        assert(rb@.subrange(0, rb@.len() as int) =~= rb@);
        if cm { lemma_prun_byte(kind@, byte@, m as int, tk, ra as int, rb@); }
    }
    let rb_a = Arc::new(rb);
    let pb_a = Arc::new(pb);
    let ntasks = part_tasks(np, workers);
    let kind_a = Arc::new(kind);
    let byte_a = Arc::new(byte);
    let pat_a = Arc::new(pv);
    let mut tasks: Vec<GenTask> = Vec::new();
    let mut t: usize = 0;
    while t < ntasks
        invariant
            cols_ok(*c, sv), np == c.np, 1 <= ntasks <= 4 * MAX_WORKERS, t <= ntasks, tasks@.len() == t,
            gen_ok((*kind_a)@, (*byte_a)@, m as int, (*pat_a)@, tk, ps),
            run_ok((*kind_a)@, (*byte_a)@, m as int, ra as int, (*rb_a)@),
            prun_ok(tk, (*pb_a)@), cm == contains_shape((*kind_a)@, m as int, ra as int, (*rb_a)@.len() as int),
            cm ==> (*pb_a)@ == (*rb_a)@,
            ns == c.ns, nsrc matches Some(x) ==> nsrc_ok(*x, sv, ps),
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre()
                && tasks@[i].lo as int == split(np as int, ntasks as int, i) && tasks@[i].hi as int == split(np as int, ntasks as int, i + 1)
                && tasks@[i].slo as int == split(ns as int, ntasks as int, i) && tasks@[i].shi as int == split(ns as int, ntasks as int, i + 1)
                && (tasks@[i].src is Some) == (nsrc is Some)
                && tasks@[i].sv@ == sv && tasks@[i].ps@ == ps,
        decreases ntasks - t,
    {
        let lo = split_exec(np, ntasks, t);
        let hi = split_exec(np, ntasks, t + 1);
        proof { lemma_split(np as int, ntasks as int, t as int, t as int + 1); }
        let slo = split_exec(ns, ntasks, t);
        let shi = split_exec(ns, ntasks, t + 1);
        proof { lemma_split(ns as int, ntasks as int, t as int, t as int + 1); }
        let src = match nsrc { Some(x) => Some(nsrc_share(x)), None => None };
        let task = GenTask {
            pkey: c.pkey, pname: c.pname, np, kind: kind_a.clone(), byte: byte_a.clone(), m, pat: pat_a.clone(),
            toks: Ghost(tk), ra, rb: rb_a.clone(), pb: pb_a.clone(), cm, lo, hi, src, slo, shi, sv: Ghost(sv), ps: Ghost(ps),
        };
        tasks.push(task);
        t = t + 1;
    }
    let ghost tasks_v = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|j: int| 0 <= j < ntasks implies keys_out(#[trigger] outs@[j].0.0@, outs@[j].0.1 as int,
            pkeys(sv, ps, split(np as int, ntasks as int, j), split(np as int, ntasks as int, j + 1))) by {
            assert(tasks_v[j].post(outs@[j]));
        }
    }
    let ghost sh = tasks_v.map_values(|x: GenTask| (x.src, x.slo, x.shi));
    proof {
        assert forall|j: int| 0 <= j < ntasks implies share_post((#[trigger] sh[j]).0, sh[j].1, sh[j].2, sv, ps, outs@[j])
            && sh[j].1 as int == split(ns as int, ntasks as int, j) && sh[j].2 as int == split(ns as int, ntasks as int, j + 1)
            && (sh[j].0 is Some) == (*nsrc is Some) by {
            assert(tasks_v[j].post(outs@[j]));
        }
    }
    let outs_a = Arc::new(outs);
    let fro = join_shares(&outs_a, nsrc, ns, ntasks, Ghost(sv), Ghost(ps), Ghost(sh));
    let pk = part_keys_of(outs_a, np, ntasks, Ghost(sv), Ghost(ps));
    Ok(Some((pk, fro)))
}

// ------------------------------------------------------------------------------------------------ the general path

/// A copy of the bytes `[s, e)` of `b`.
pub fn copy_bytes(b: &[u8], s: usize, e: usize) -> (v: Vec<u8>)
    requires s <= e <= b@.len(),
    ensures v@ == b@.subrange(s as int, e as int),
{
    let mut v: Vec<u8> = Vec::with_capacity(e - s);
    let mut i = s;
    while i < e
        invariant s <= i <= e, e <= b@.len(), v@ == b@.subrange(s as int, i as int),
        decreases e - i,
    {
        v.push(b[i]);
        i = i + 1;
        proof { assert(v@ =~= b@.subrange(s as int, i as int)); }
    }
    v
}

/// The keys of all matching part rows by the verified `LIKE` on every name (serial); `Err(())` when some name's
/// `LIKE` raises.
pub fn part_keys_general(c: &Cols, pat: &[u8], Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<Vec<i64>, ()>)
    requires cols_ok(*c, sv), pat@ == pat_of(ps),
    ensures
        r is Err ==> !likes_ok(sv, ps),
        r matches Ok(keys) ==> likes_ok(sv, ps) && keys_out(keys@, keys@.len() as int, pkeys(sv, ps, 0, n_p(sv) as int)),
{
    let np = c.np;
    let pat_v = EVal::Text(copy_bytes(pat, 0, pat.len()));
    let mut esc_bytes: Vec<u8> = Vec::new();
    esc_bytes.push(92u8);
    let esc_v = EVal::Text(esc_bytes);
    proof {
        assert(pat@.subrange(0, pat@.len() as int) =~= pat@);
        assert(esc_bytes@ =~= esc());
    }
    let mut keys: Vec<i64> = Vec::new();
    let mut r: usize = 0;
    while r < np
        invariant
            cols_ok(*c, sv), np == c.np, r <= np,
            pat_v@ == Val::Text(pat_of(ps)), esc_v@ == Val::Text(esc()),
            forall|p: int| 0 <= p < r ==> like_ok(#[trigger] pname(sv, p), pat_of(ps)),
            keys_out(keys@, keys@.len() as int, pkeys(sv, ps, 0, r as int)),
        decreases np - r,
    {
        let (s, e) = text_range(c.pname, r, Ghost(pname_col(sv)), Ghost(n_p(sv) as int));
        let name = EVal::Text(copy_bytes(c.pname.bytes, s, e));
        let res = like_value_exec(&name, &pat_v, &esc_v);
        proof {
            assert(name@ == Val::Text(pname(sv, r as int)));
            assert(view_result(res) == like_res(pname(sv, r as int), pat_of(ps)));
            crate::agent::den_part::lemma_like_res(pname(sv, r as int), pat_of(ps));
            lemma_pkeys_step(sv, ps, 0, r as int);
        }
        match res {
            Ok(EVal::Bool(b)) => {
                if b {
                    keys.push(c.pkey[r]);
                    proof {
                        assert(keys@.len() as int == pkeys(sv, ps, 0, r as int + 1).len());
                    }
                }
            },
            Ok(_) => {
                proof { assert(false); }
            },
            Err(_) => {
                return Err(());
            },
        }
        r = r + 1;
    }
    Ok(keys)
}

} // verus!
