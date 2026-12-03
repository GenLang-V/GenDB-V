//! The query's executable phases over the stored columns (`columns::Cols`), each with the model fact it
//! establishes:
//! - `nations_in_region`: which nation rows belong to a region named `$3`;
//! - `phase1` (parallel): the qualifying part keys (fast `LIKE '%lit'` path) and the region flag of
//!   every supplier, plus whether supplier keys are dense;
//! - `par_part_keys` (parallel): the qualifying part keys for any other pattern over character ids (the remaining
//!   patterns: `scan_general`);
//! - `phase2` (parallel): the hits (`sem_plan::hit`) of each scan range, in increasing row order, with their fields.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::fns::like::like_value;
use crate::exec::value::*;
use crate::exec::fns::like::like_value_exec;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::model::*;
use crate::agent::sem_ast::backslash;
use crate::agent::sem_outer::{like_res, part_ok, lemma_like_res};
use crate::agent::sem_plan::*;
use crate::agent::columns::*;
use crate::agent::scan_part::*;
use crate::agent::scan_partsupp::*;
use crate::agent::topk::text_slice;
use crate::agent::common::slot_buffer::{SlotBuffer, zeroed_cap};
use crate::agent::common::key_set::{KeySet, BLOCK};
use crate::agent::common::key_index::{KeyMap, FlagMap};
use crate::agent::common::rounds::run_rounds;
use crate::agent::common::key_set::bit_at;
use crate::agent::common::like_dp::{toks_of, BitPat};
use crate::agent::common::like_chars::{ctokens_ok, lemma_like_chars, ids_of, MAX_ALPHA};
use crate::agent::common::like_collapse::{collapse_any, same_std};
use crate::agent::common::like_dp::{CODE_ANY, tok_of, achars};
use crate::agent::scan_general::nlit;
use crate::exec::chars::view_chars;
use crate::agent::scan_like::{LikeScan, LikeTask};
use crate::spec::fns::like::like_std;
use crate::spec::chars::chars;
use crate::agent::common::like_suffix::{ends_with, suffix_pattern, lemma_like_suffix};

verus! {

// ------------------------------------------------------------------------------------------ small helpers

/// Byte equality of two slices.
pub fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures r == (a@ == b@),
{
    let n = a.len();
    if n != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant n == a@.len(), n == b@.len(), i <= n, forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases n - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    assert(a@ =~= b@);
    true
}

/// A copy of a byte slice.
pub fn to_vec(s: &[u8]) -> (v: Vec<u8>)
    ensures v@ == s@,
{
    let n = s.len();
    let mut v: Vec<u8> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant n == s@.len(), i <= n, v@ == s@.subrange(0, i as int),
        decreases n - i,
    {
        v.push(s[i]);
        i = i + 1;
        assert(v@ =~= s@.subrange(0, i as int));
    }
    assert(s@.subrange(0, n as int) =~= s@);
    v
}

// ------------------------------------------------------------------------------------------ nations of the region

/// Nation row `d` belongs to a region row named `rp`.
pub open spec fn nat_in_reg(sv: StoresView, rp: Seq<u8>, d: int) -> bool {
    exists|e: int| 0 <= e < reg_n(sv) && #[trigger] r_keys(sv)[e] == n_rks(sv)[d] && r_name(sv, e) == rp
}

/// For every nation row whether it belongs to a region named `rp` (the region row of its key is found through a
/// `KeyMap` of the region keys; keys are unique, so it is the only candidate).
pub fn nations_in_region(c: &Cols, rp: &[u8], Ghost(sv): Ghost<StoresView>) -> (ok: Vec<bool>)
    requires cols_ok(*c, sv), keys_unique(r_keys(sv)),
    ensures ok@.len() == nat_n(sv), forall|d: int| 0 <= d < nat_n(sv) ==> #[trigger] ok@[d] == nat_in_reg(sv, rp@, d),
{
    let rmap = KeyMap::new(c.r_keys, c.nr);
    let mut ok: Vec<bool> = Vec::with_capacity(c.nn);
    let mut d: usize = 0;
    while d < c.nn
        invariant
            cols_ok(*c, sv),
            keys_unique(r_keys(sv)),
            rmap.wf(c.r_keys@),
            d <= c.nn,
            ok@.len() == d,
            forall|x: int| 0 <= x < d ==> #[trigger] ok@[x] == nat_in_reg(sv, rp@, x),
        decreases c.nn - d,
    {
        let found = match rmap.find(c.r_keys, c.nr, c.n_rks[d]) {
            Some(e) => {
                let name = text_slice(c.r_name.off, c.r_name.bytes, c.r_name.n, c.r_name.blen, e);
                assert(name@ == r_name(sv, e as int));
                let f = bytes_eq(name, rp);
                proof {
                    if nat_in_reg(sv, rp@, d as int) {
                        let e2 = choose|e2: int| 0 <= e2 < reg_n(sv) && #[trigger] r_keys(sv)[e2] == n_rks(sv)[d as int] && r_name(sv, e2) == rp@;
                        assert(e2 == e as int);
                    }
                }
                f
            },
            None => false,
        };
        ok.push(found);
        d = d + 1;
    }
    ok
}

/// The scans' supplier flags (`scan_part::supp_in_region` over the nation flags) are the model's region test.
pub proof fn lemma_supp_flags(sv: StoresView, rp: Seq<u8>, nat_ok: Seq<bool>, b: int)
    requires
        nat_ok.len() == nat_n(sv),
        forall|d: int| 0 <= d < nat_n(sv) ==> #[trigger] nat_ok[d] == nat_in_reg(sv, rp, d),
    ensures supp_in_region(s_nks(sv), n_keys(sv), nat_ok, b) == supp_in_reg(sv, rp, b),
{
    if supp_in_region(s_nks(sv), n_keys(sv), nat_ok, b) {
        let d = choose|d: int| 0 <= d < n_keys(sv).len() && n_keys(sv)[d] == s_nks(sv)[b] && #[trigger] nat_ok[d];
        assert(nat_in_reg(sv, rp, d));
        let e = choose|e: int| 0 <= e < reg_n(sv) && #[trigger] r_keys(sv)[e] == n_rks(sv)[d] && r_name(sv, e) == rp;
        assert(supp_in_reg(sv, rp, b));
    }
    if supp_in_reg(sv, rp, b) {
        let (d, e) = choose|d: int, e: int| 0 <= d < nat_n(sv) && 0 <= e < reg_n(sv)
            && #[trigger] n_keys(sv)[d] == s_nks(sv)[b] && n_rks(sv)[d] == #[trigger] r_keys(sv)[e] && r_name(sv, e) == rp;
        assert(nat_in_reg(sv, rp, d));
        assert(nat_ok[d]);
    }
}

// ------------------------------------------------------------------------------------------ qualifying part keys

/// `ks` holds exactly the keys of the qualifying parts.
pub open spec fn qkeys_ok(sv: StoresView, v: int, pat: Seq<u8>, ks: Seq<i64>) -> bool {
    forall|k: i64| (exists|j: int| 0 <= j < ks.len() && #[trigger] ks[j] == k) <==> qual_key(sv, v, pat, k as int)
}

/// `k` is the key of a qualifying part row below `end`.
pub open spec fn key_from_part(sv: StoresView, v: int, pat: Seq<u8>, k: i64, end: int) -> bool {
    exists|x: int| 0 <= x < end && #[trigger] p_keys(sv)[x] == k && part_ok(sv, v, pat, x)
}

/// `k` occurs in `ks`.
pub open spec fn in_keys(ks: Seq<i64>, k: i64) -> bool {
    exists|j: int| 0 <= j < ks.len() && ks[j] == k
}

/// No part row's `LIKE` fails.
pub open spec fn like_ok_all(sv: StoresView, pat: Seq<u8>) -> bool {
    forall|a: int| 0 <= a < part_n(sv) ==> #[trigger] like_res(p_type(sv, a), pat) is Ok
}

// ------------------------------------------------------------------------------------------ general LIKE (parallel)

/// The general part scan with token codes `codes` over part rows `[lo, hi)`.
pub open spec fn like_scan_of(c: Cols, v: i64, codes: Arc<Vec<u16>>, m: usize, nl: usize, bp: Arc<BitPat>, use_bp: bool,
    alpha: Arc<Vec<Vec<u8>>>, lo: usize, hi: usize) -> LikeScan {
    LikeScan { sizes: c.p_sizes, keys: c.p_keys, toff: c.p_type.off, tbytes: c.p_type.bytes, tlen: c.p_type.blen, n: c.np,
        lo, hi, target: v, codes, m, nl, bp, use_bp, alpha }
}

/// The general scan's condition is the model's part condition, and `LIKE` never fails.
pub proof fn lemma_like_part(c: Cols, sv: StoresView, v: i64, pat: Seq<u8>, cin: Seq<u16>, codes: Arc<Vec<u16>>, m: usize, nl: usize,
    bp: Arc<BitPat>, use_bp: bool, alpha: Arc<Vec<Vec<u8>>>, lo: usize, hi: usize, a: int)
    requires cols_ok(c, sv), ctokens_ok(pat, view_chars(alpha@), cin), same_std(cin, codes@), 0 <= a < c.np,
    ensures
        like_scan_of(c, v, codes, m, nl, bp, use_bp, alpha, lo, hi).hit(a) == part_ok(sv, v as int, pat, a),
        like_res(p_type(sv, a), pat) is Ok,
{
    assert(text_row(c.p_type.off@, c.p_type.bytes@, a) == p_type(sv, a));
    lemma_like_chars(p_type(sv, a), pat, view_chars(alpha@), cin);
    let tt = achars(ids_of(view_chars(alpha@), chars(p_type(sv, a))));
    assert(like_std(tt, toks_of(codes@), 0, 0) == like_std(tt, toks_of(cin), 0, 0));
    assert(backslash() == seq![92u8]);
}

/// `k` is the key of a hit row of `g` below `end`.
pub open spec fn like_sourced(g: LikeScan, k: i64, end: int) -> bool {
    exists|y: int| 0 <= y < end && #[trigger] g.hit(y) && g.keys@[y] == k
}

/// Append a task's collected keys (rows `[s.lo, s.hi)` of the global scan `g`) to the keys of the rows below `s.lo`.
fn append_keys(ks: &mut Vec<i64>, buf: SlotBuffer<i64>, Ghost(g): Ghost<LikeScan>, Ghost(s): Ghost<LikeScan>)
    requires
        buf.wf(),
        s.lists(buf.view(), s.hi as int),
        s.keys@ == g.keys@,
        s.lo <= s.hi,
        forall|y: int| #[trigger] s.hit(y) == g.hit(y),
        forall|j: int| 0 <= j < old(ks)@.len() ==> like_sourced(g, #[trigger] old(ks)@[j], s.lo as int),
        forall|y: int| 0 <= y < s.lo && #[trigger] g.hit(y) ==> in_keys(old(ks)@, g.keys@[y]),
    ensures
        forall|j: int| 0 <= j < final(ks)@.len() ==> like_sourced(g, #[trigger] final(ks)@[j], s.hi as int),
        forall|y: int| 0 <= y < s.hi && #[trigger] g.hit(y) ==> in_keys(final(ks)@, g.keys@[y]),
{
    let ghost k0 = ks@;
    let mut got = buf.into_vec();
    let ghost gv = got@;
    ks.append(&mut got);
    proof {
        assert(ks@ == k0 + gv);
        assert forall|j: int| 0 <= j < ks@.len() implies like_sourced(g, #[trigger] ks@[j], s.hi as int) by {
            if j < k0.len() {
                assert(ks@[j] == k0[j]);
                assert(like_sourced(g, k0[j], s.lo as int));
                let y = choose|y: int| 0 <= y < s.lo && #[trigger] g.hit(y) && g.keys@[y] == k0[j];
            } else {
                assert(ks@[j] == gv[j - k0.len()]);
                assert(s.src(gv[j - k0.len()], s.hi as int));
                let y = choose|y: int| s.lo <= y < s.hi && #[trigger] s.hit(y) && s.keys@[y] == gv[j - k0.len()];
                assert(g.hit(y));
            }
        }
        assert forall|y: int| 0 <= y < s.hi && #[trigger] g.hit(y) implies in_keys(ks@, g.keys@[y]) by {
            if y < s.lo {
                assert(in_keys(k0, g.keys@[y]));
                let j = choose|j: int| 0 <= j < k0.len() && k0[j] == g.keys@[y];
                assert(ks@[j] == k0[j]);
            } else {
                assert(s.hit(y));
                let j = choose|j: int| 0 <= j < gv.len() && gv[j] == s.keys@[y];
                assert(ks@[k0.len() + j] == gv[j]);
            }
        }
    }
}

/// The keys of the parts with `p_size = v AND p_type LIKE pat` for a pattern tokenized over character ids
/// (`like_chars`), scanned in parallel; `None` only for a pattern of more than 0xFFFF tokens.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn par_part_keys(c: &Cols, Ghost(sv): Ghost<StoresView>, v: i64, Ghost(pat): Ghost<Seq<u8>>, codes0: Vec<u16>,
    alpha: Vec<Vec<u8>>, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Option<Vec<i64>>, WorkerFailure>)
    requires cols_ok(*c, sv), ctokens_ok(pat, view_chars(alpha@), codes0@), alpha@.len() <= MAX_ALPHA, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some(ks)) ==> like_ok_all(sv, pat) && qkeys_ok(sv, v as int, pat, ks@),
{
    // Runs of `%` matched as one `%` (`like_collapse`).
    let ghost cin = codes0@;
    let codes = collapse_any(&codes0);
    let m = codes.len();
    // Tokens that take a character: a type of fewer bytes does not match.
    let mut nl: usize = 0;
    let mut q: usize = m;
    while q > 0
        invariant
            q <= m, m == codes@.len(), nl <= m - q,
            forall|j: int| 0 <= j < codes@.len() ==> #[trigger] codes@[j] <= CODE_ANY,
            nl as int == nlit(toks_of(codes@), q as int),
        decreases q,
    {
        q = q - 1;
        proof { assert(toks_of(codes@)[q as int] == tok_of(codes@[q as int])); }
        if codes[q] != CODE_ANY {
            nl = nl + 1;
        }
    }
    if m > 0xFFFF {
        return Ok(None);
    }
    // Up to 62 tokens: the bit-parallel matcher (one word per text position).
    let use_bp = m <= 62;
    let bp = if use_bp { BitPat::new(&codes) } else { BitPat { lm: Vec::new(), any: 0, anys: Vec::new(), m: 0 } };
    let ca = Arc::new(codes);
    let bpa = Arc::new(bp);
    let aa = Arc::new(alpha);
    let ghost g = like_scan_of(*c, v, ca, m, nl, bpa, use_bp, aa, 0, c.np);
    // Four tasks per worker: rows that need matching (the requested size, long or non-ASCII types) can cluster.
    let nt = if workers == 1 { 1 } else { workers * 4 };
    let chunk = if c.np / nt == 0 { 1 } else { c.np / nt };
    let mut tasks: Vec<LikeTask> = Vec::new();
    let mut rg: Vec<(usize, usize)> = Vec::new();
    let mut lo: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv),
            ctokens_ok(pat, view_chars(aa@), cin), same_std(cin, ca@), aa@.len() <= MAX_ALPHA, m == ca@.len(), m <= 0xFFFF,
            forall|j: int| 0 <= j < ca@.len() ==> #[trigger] ca@[j] <= CODE_ANY,
            nl as int == nlit(toks_of(ca@), 0),
            use_bp ==> bpa.wf(ca@),
            1 <= nt <= 4 * MAX_WORKERS,
            t <= nt, lo <= c.np,
            tasks@.len() == t, rg@.len() == t,
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre()
                && tasks@[i].scan == like_scan_of(*c, v, ca, m, nl, bpa, use_bp, aa, rg@[i].0, rg@[i].1),
            forall|i: int| 0 < i < t ==> (#[trigger] rg@[i]).0 == rg@[i - 1].1,
            t > 0 ==> rg@[0].0 == 0 && rg@[t - 1].1 == lo,
            t == 0 ==> lo == 0,
            t == nt ==> lo == c.np,
        decreases nt - t,
    {
        let hi = if t + 1 == nt { c.np } else if c.np - lo > chunk { lo + chunk } else { c.np };
        let scan = LikeScan { sizes: c.p_sizes, keys: c.p_keys, toff: c.p_type.off, tbytes: c.p_type.bytes, tlen: c.p_type.blen,
            n: c.np, lo, hi, target: v, codes: ca.clone(), m, nl, bp: bpa.clone(), use_bp, alpha: aa.clone() };
        let task = LikeTask { scan };
        let ghost t0 = tasks@;
        let ghost r0 = rg@;
        tasks.push(task);
        rg.push((lo, hi));
        proof {
            assert forall|i: int| 0 <= i < t + 1 implies (#[trigger] tasks@[i]).pre()
                && tasks@[i].scan == like_scan_of(*c, v, ca, m, nl, bpa, use_bp, aa, rg@[i].0, rg@[i].1) by {
                if i < t { assert(tasks@[i] == t0[i]); assert(rg@[i] == r0[i]); }
            }
            assert forall|i: int| 0 < i < t + 1 implies (#[trigger] rg@[i]).0 == rg@[i - 1].1 by {
                if i < t { assert(rg@[i] == r0[i]); assert(rg@[i - 1] == r0[i - 1]); }
            }
        }
        lo = hi;
        t = t + 1;
    }
    let ghost tg = tasks@;
    proof {
        assert forall|q: int| 0 <= q < nt implies (#[trigger] rg@[q]).0 <= rg@[q].1 <= c.np by {
            assert(tg[q].pre());
            assert(tg[q].scan.wf());
        }
    }
    let outs = match run_rounds(tasks, workers, dispatch) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    // Merge in row order: the keys collected by each task.
    let mut total: usize = 0;
    let mut i: usize = 0;
    while i < nt
        invariant outs@.len() == nt, i <= nt,
        decreases nt - i,
    {
        let u = outs[i].0.used();
        total = if total > usize::MAX - u { usize::MAX } else { total + u };
        i = i + 1;
    }
    let mut ks: Vec<i64> = Vec::with_capacity(total);
    let mut outs = outs;
    let ghost outs0 = outs@;
    let mut i: usize = 0;
    while i < nt
        invariant
            cols_ok(*c, sv),
            ctokens_ok(pat, view_chars(aa@), cin), same_std(cin, ca@), m == ca@.len(),
            g == like_scan_of(*c, v, ca, m, nl, bpa, use_bp, aa, 0, c.np),
            1 <= nt, i <= nt,
            outs0.len() == nt, tg.len() == nt, rg@.len() == nt,
            outs@.len() == nt - i,
            forall|q: int| 0 <= q < nt - i ==> #[trigger] outs@[q] == outs0[q + i],
            forall|q: int| 0 <= q < nt ==> #[trigger] tg[q].post(outs0[q]),
            forall|q: int| 0 <= q < nt ==> (#[trigger] tg[q]).scan == like_scan_of(*c, v, ca, m, nl, bpa, use_bp, aa, rg@[q].0, rg@[q].1),
            forall|q: int| 0 < q < nt ==> (#[trigger] rg@[q]).0 == rg@[q - 1].1,
            rg@[0].0 == 0 && rg@[nt - 1].1 == c.np,
            forall|q: int| 0 <= q < nt ==> (#[trigger] rg@[q]).0 <= rg@[q].1 <= c.np,
            forall|j: int| 0 <= j < ks@.len() ==> like_sourced(g, #[trigger] ks@[j], if i == 0 { 0 } else { rg@[i - 1].1 as int }),
            forall|y: int| 0 <= y < (if i == 0 { 0 } else { rg@[i - 1].1 as int }) && #[trigger] g.hit(y) ==> in_keys(ks@, c.p_keys@[y]),
        decreases nt - i,
    {
        let ghost tk = tg[i as int];
        proof {
            assert(outs@[0] == outs0[i as int]);
            assert(tk.post(outs0[i as int]));
            if i > 0 { assert(rg@[i as int].0 == rg@[i - 1].1); }
            assert(rg@[i as int].0 <= rg@[i as int].1 <= c.np);
        }
        let ghost ob = outs@;
        let (buf, ok) = outs.remove(0);
        proof {
            assert((buf, ok) == outs0[i as int]);
            assert forall|q: int| 0 <= q < nt - (i + 1) implies #[trigger] outs@[q] == outs0[q + i + 1] by {
                assert(outs@[q] == ob[q + 1]);
            }
        }
        if !ok {
            return Ok(None);
        }
        proof {
            assert forall|y: int| #[trigger] tk.scan.hit(y) == g.hit(y) by {}
        }
        append_keys(&mut ks, buf, Ghost(g), Ghost(tk.scan));
        i = i + 1;
    }
    proof {
        assert forall|a: int| 0 <= a < part_n(sv) implies #[trigger] like_res(p_type(sv, a), pat) is Ok by {
            lemma_like_part(*c, sv, v, pat, cin, ca, m, nl, bpa, use_bp, aa, 0, c.np, a);
        }
        assert forall|k: i64| (exists|j: int| 0 <= j < ks@.len() && #[trigger] ks@[j] == k) <==> qual_key(sv, v as int, pat, k as int) by {
            if exists|j: int| 0 <= j < ks@.len() && #[trigger] ks@[j] == k {
                let j = choose|j: int| 0 <= j < ks@.len() && #[trigger] ks@[j] == k;
                assert(like_sourced(g, ks@[j], c.np as int));
                let y = choose|y: int| 0 <= y < c.np && #[trigger] g.hit(y) && g.keys@[y] == ks@[j];
                lemma_like_part(*c, sv, v, pat, cin, ca, m, nl, bpa, use_bp, aa, 0, c.np, y);
                assert(p_keys(sv)[y] == k);
            }
            if qual_key(sv, v as int, pat, k as int) {
                let y = choose|y: int| 0 <= y < part_n(sv) && #[trigger] p_keys(sv)[y] == k as int && part_ok(sv, v as int, pat, y);
                lemma_like_part(*c, sv, v, pat, cin, ca, m, nl, bpa, use_bp, aa, 0, c.np, y);
                assert(g.hit(y));
                assert(in_keys(ks@, c.p_keys@[y]));
                let j = choose|j: int| 0 <= j < ks@.len() && ks@[j] == c.p_keys@[y];
            }
        }
    }
    Ok(Some(ks))
}

// ------------------------------------------------------------------------------------------ phase 1 (parallel)

/// The part scan over all part rows with the scans' parameters (`lo = 0`).
pub open spec fn global_part_scan(c: Cols, v: i64, suffix: &'static [u8]) -> PartScan {
    PartScan { sizes: c.p_sizes, keys: c.p_keys, toff: c.p_type.off, tbytes: c.p_type.bytes, tlen: c.p_type.blen, n: c.np,
        lo: 0, hi: c.np, target: v, suffix, slen: suffix@.len() as usize }
}

/// The part scan's condition is the model's part condition on the fast path.
pub proof fn lemma_part_hit_fast(c: Cols, sv: StoresView, v: i64, pat: Seq<u8>, suffix: &'static [u8], a: int)
    requires cols_ok(c, sv), suffix_pattern(pat), suffix@ == pat.subrange(1, pat.len() as int), 0 <= a < c.np,
    ensures
        global_part_scan(c, v, suffix).hit(a) == part_ok(sv, v as int, pat, a),
        like_res(p_type(sv, a), pat) is Ok,
{
    assert(text_row(c.p_type.off@, c.p_type.bytes@, a) == p_type(sv, a));
    lemma_like_suffix(p_type(sv, a), pat);
    assert(backslash() == seq![92u8]);
}

/// Result of phase 1: the qualifying part keys (fast path), the region flag of every supplier and whether supplier
/// keys are `s_keys[0] + b`.
pub struct Phase1 {
    pub qkeys: Vec<i64>,
    pub flags: Vec<bool>,
    pub dense: bool,
    pub nflag: usize,
}

pub open spec fn phase1_ok(c: Cols, sv: StoresView, v: i64, pat: Seq<u8>, rp: Seq<u8>, fast: bool, p: Phase1) -> bool {
    &&& p.flags@.len() == supp_n(sv)
    &&& forall|b: int| 0 <= b < supp_n(sv) ==> #[trigger] p.flags@[b] == supp_in_reg(sv, rp, b)
    &&& p.dense ==> forall|b: int| 0 <= b < supp_n(sv) ==> #[trigger] s_keys(sv)[b] == s_keys(sv)[0] + b
    &&& fast ==> qkeys_ok(sv, v as int, pat, p.qkeys@) && like_ok_all(sv, pat)
}

/// The part lane of the global part scan `g` over rows `r` with fresh buffers.
pub open spec fn part_lane_of(g: PartScan, l: PartLane, r: (usize, usize)) -> bool {
    l.pre() && l.scan == (PartScan { lo: r.0, hi: r.1, ..g })
}

/// Phase 1 tasks: task `i` holds part lanes `4i .. 4i + 3` of the chained part ranges `pr` and supplier range `sr[i]`.
pub open spec fn tasks1_ok(c: Cols, v: i64, suffix: &'static [u8], nat_arc: Arc<Vec<bool>>, nmap: Arc<KeyMap>, sbase: i64, tasks: Seq<ScanTask1>,
    pr: Seq<(usize, usize)>, sr: Seq<(usize, usize)>) -> bool
{
    let g = global_part_scan(c, v, suffix);
    &&& pr.len() == 4 * tasks.len() && sr.len() == tasks.len()
    &&& forall|i: int| 0 <= i < tasks.len() ==> {
        let t = #[trigger] tasks[i];
        &&& t.pre()
        &&& part_lane_of(g, t.p0, pr[4 * i]) && part_lane_of(g, t.p1, pr[4 * i + 1])
        &&& part_lane_of(g, t.p2, pr[4 * i + 2]) && part_lane_of(g, t.p3, pr[4 * i + 3])
        &&& t.supp == (SuppScan { skeys: c.s_keys, snk: c.s_nks, ns: c.ns, slo: sr[i].0, shi: sr[i].1, base: sbase,
                nat_keys: c.n_keys, nn: c.nn, nat_ok: nat_arc, nmap })
    }
    &&& forall|j: int| 0 < j < pr.len() ==> #[trigger] pr[j].0 == pr[j - 1].1
    &&& forall|i: int| 0 < i < sr.len() ==> #[trigger] sr[i].0 == sr[i - 1].1
}

/// A part lane over `[lo, hi)` whose key buffer (allocated by its task, growing with its hits) has room for every row.
fn make_part_lane(c: &Cols, Ghost(sv): Ghost<StoresView>, v: i64, suffix: &'static [u8], slen: usize, lo: usize, hi: usize) -> (l: PartLane)
    requires
        cols_ok(*c, sv),
        lo <= hi <= c.np,
        slen == suffix@.len(),
    ensures part_lane_of(global_part_scan(*c, v, suffix), l, (lo, hi)),
{
    let scan = PartScan { sizes: c.p_sizes, keys: c.p_keys, toff: c.p_type.off, tbytes: c.p_type.bytes, tlen: c.p_type.blen,
        n: c.np, lo, hi, target: v, suffix, slen };
    PartLane { scan, cap: zeroed_cap((hi - lo) / 128 + 64, hi - lo) }
}

/// The rescan tasks `redo` scan the ranges `rr` of the global part scan `g`.
pub open spec fn part_redo_ok(g: PartScan, redo: Seq<PartRedo>, rr: Seq<(usize, usize)>) -> bool {
    &&& redo.len() == rr.len()
    &&& forall|r: int| 0 <= r < redo.len() ==> (#[trigger] redo[r]).pre() && redo[r].scan == (PartScan { lo: rr[r].0, hi: rr[r].1, ..g })
}

/// The rescan outputs `ro` of the ranges `rr` of the global part scan `g`.
pub open spec fn part_redo_outs(g: PartScan, ro: Seq<(SlotBuffer<i64>, bool)>, rr: Seq<(usize, usize)>) -> bool {
    &&& ro.len() == rr.len()
    &&& forall|r: int| 0 <= r < ro.len() ==> (#[trigger] ro[r]).0.wf()
        && (ro[r].1 ==> (PartScan { lo: rr[r].0, hi: rr[r].1, ..g }).covers(rr[r].1 as int, ro[r].0.view()))
}

/// Queue a rescan of part lane `[lo, hi)` when its buffer overflowed (`complete == false`).
fn push_part_redo(c: &Cols, v: i64, suffix: &'static [u8], slen: usize, lo: usize, hi: usize, complete: bool,
    redo: &mut Vec<PartRedo>, rr: &mut Vec<(usize, usize)>, Ghost(l): Ghost<PartLane>)
    requires
        slen == suffix@.len(),
        part_lane_of(global_part_scan(*c, v, suffix), l, (lo, hi)),
        part_redo_ok(global_part_scan(*c, v, suffix), old(redo)@, old(rr)@),
    ensures part_redo_ok(global_part_scan(*c, v, suffix), final(redo)@, final(rr)@),
{
    if !complete {
        let ghost g = global_part_scan(*c, v, suffix);
        let scan = PartScan { sizes: c.p_sizes, keys: c.p_keys, toff: c.p_type.off, tbytes: c.p_type.bytes, tlen: c.p_type.blen,
            n: c.np, lo, hi, target: v, suffix, slen };
        assert(scan == l.scan);
        let t = PartRedo { scan };
        let ghost r0 = redo@;
        let ghost q0 = rr@;
        redo.push(t);
        rr.push((lo, hi));
        proof {
            assert forall|r: int| 0 <= r < redo@.len() implies (#[trigger] redo@[r]).pre()
                && redo@[r].scan == (PartScan { lo: rr@[r].0, hi: rr@[r].1, ..g }) by {
                if r < r0.len() { assert(redo@[r] == r0[r]); assert(rr@[r] == q0[r]); }
            }
        }
    }
}

/// Append the keys of part lane `[lo, hi)` to `qkeys`: its own when complete, else the next queued rescan output
/// when it is this lane's (a serial rescan otherwise).
fn append_part_lane(c: &Cols, v: i64, suffix: &'static [u8], slen: usize, lo: usize, hi: usize, o: PartLaneOut,
    qkeys: &mut Vec<i64>, rr: &mut Vec<(usize, usize)>, ro: &mut Vec<(SlotBuffer<i64>, bool)>, Ghost(l): Ghost<PartLane>)
    requires
        slen == suffix@.len(),
        part_lane_of(global_part_scan(*c, v, suffix), l, (lo, hi)),
        part_lane_post(l, o),
        global_part_scan(*c, v, suffix).covers(lo as int, old(qkeys)@),
        part_redo_outs(global_part_scan(*c, v, suffix), old(ro)@, old(rr)@),
    ensures
        global_part_scan(*c, v, suffix).covers(hi as int, final(qkeys)@),
        part_redo_outs(global_part_scan(*c, v, suffix), final(ro)@, final(rr)@),
{
    let ghost g = global_part_scan(*c, v, suffix);
    let mut keys = if o.complete {
        o.keys.into_vec()
    } else {
        let mut got: Option<Vec<i64>> = None;
        if ro.len() > 0 && rr[0].0 == lo && rr[0].1 == hi {
            let ghost o0 = ro@;
            let ghost q0 = rr@;
            let (buf, ok) = ro.remove(0);
            let _ = rr.remove(0);
            proof {
                assert((buf, ok) == o0[0]);
                assert forall|r: int| 0 <= r < ro@.len() implies (#[trigger] ro@[r]).0.wf()
                    && (ro@[r].1 ==> (PartScan { lo: rr@[r].0, hi: rr@[r].1, ..g }).covers(rr@[r].1 as int, ro@[r].0.view())) by {
                    assert(ro@[r] == o0[r + 1]);
                    assert(rr@[r] == q0[r + 1]);
                }
            }
            if ok {
                got = Some(buf.into_vec());
            }
        }
        match got {
            Some(k) => k,
            None => {
                let ps = PartScan { sizes: c.p_sizes, keys: c.p_keys, toff: c.p_type.off, tbytes: c.p_type.bytes, tlen: c.p_type.blen,
                    n: c.np, lo, hi, target: v, suffix, slen };
                assert(ps == l.scan);
                let (buf, done) = ps.run_scan(SlotBuffer::new(hi - lo, 0i64));
                assert(done);
                buf.into_vec()
            },
        }
    };
    proof {
        assert(l.scan.covers(hi as int, keys@));
        lemma_covers_concat(g, l.scan, lo as int, hi as int, qkeys@, keys@);
    }
    qkeys.append(&mut keys);
}

/// Scan the parts (fast path only) and the suppliers in parallel.
pub fn phase1(c: &Cols, Ghost(sv): Ghost<StoresView>, fast: bool, suffix: &'static [u8], v: i64, Ghost(pat): Ghost<Seq<u8>>,
    nat_ok: Vec<bool>, Ghost(rp): Ghost<Seq<u8>>, nmap: Arc<KeyMap>, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<Phase1, WorkerFailure>)
    requires
        cols_ok(*c, sv),
        nmap.wf(n_keys(sv)),
        keys_unique(n_keys(sv)),
        1 <= workers <= MAX_WORKERS,
        c.np >= 1, c.ns >= 1,
        nat_ok@.len() == nat_n(sv),
        forall|d: int| 0 <= d < nat_n(sv) ==> #[trigger] nat_ok@[d] == nat_in_reg(sv, rp, d),
        fast ==> suffix_pattern(pat) && suffix@ == pat.subrange(1, pat.len() as int),
    ensures r matches Ok(p) ==> phase1_ok(*c, sv, v, pat, rp, fast, p),
{
    let nt = workers;
    let np_fast = if fast { c.np } else { 0 };
    let nl = 4 * nt;
    let pchunk = if np_fast / nl == 0 { 1 } else { np_fast / nl };
    let tchunk = if np_fast / nt == 0 { 1 } else { np_fast / nt };
    let schunk = if c.ns / nt == 0 { 1 } else { c.ns / nt };
    let nat_arc = Arc::new(nat_ok);
    let sbase = c.s_keys[0];
    let slen = suffix.len();
    let ghost g = global_part_scan(*c, v, suffix);
    let mut tasks: Vec<ScanTask1> = Vec::new();
    let mut pr: Vec<(usize, usize)> = Vec::new();
    let mut sr: Vec<(usize, usize)> = Vec::new();
    let mut plo: usize = 0;
    let mut slo: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv),
            nt == workers, 1 <= nt <= MAX_WORKERS,
            t <= nt,
            slen == suffix@.len(),
            np_fast == (if fast { c.np } else { 0 }),
            plo <= np_fast, slo <= c.ns,
            tasks@.len() == t,
            (*nat_arc)@ == nat_ok@,
            nat_ok@.len() == nat_n(sv),
            g == global_part_scan(*c, v, suffix),
            tasks1_ok(*c, v, suffix, nat_arc, nmap, sbase, tasks@, pr@, sr@),
            t == 0 ==> plo == 0 && slo == 0,
            t > 0 ==> pr@[4 * t - 1].1 == plo && sr@[t - 1].1 == slo,
            t > 0 ==> pr@[0].0 == 0 && sr@[0].0 == 0,
            t == nt && t > 0 ==> plo == np_fast && slo == c.ns,
            keys_unique(n_keys(sv)),
            nmap.wf(n_keys(sv)),
        decreases nt - t,
    {
        let last = t + 1 == nt;
        // Four lanes per task keep four memory streams in flight on one thread; with many tasks the scan is bound
        // by the memory bandwidth instead, so lane 0 takes the whole task range.
        let (h0, h1, h2, h3) = if nt < LANE_TASKS {
            let h0 = next_hi(plo, np_fast, pchunk, false);
            let h1 = next_hi(h0, np_fast, pchunk, false);
            let h2 = next_hi(h1, np_fast, pchunk, false);
            (h0, h1, h2, next_hi(h2, np_fast, pchunk, last))
        } else {
            let h0 = next_hi(plo, np_fast, tchunk, last);
            (h0, h0, h0, h0)
        };
        let shi = next_hi(slo, c.ns, schunk, last);
        let p0 = make_part_lane(c, Ghost(sv), v, suffix, slen, plo, h0);
        let p1 = make_part_lane(c, Ghost(sv), v, suffix, slen, h0, h1);
        let p2 = make_part_lane(c, Ghost(sv), v, suffix, slen, h1, h2);
        let p3 = make_part_lane(c, Ghost(sv), v, suffix, slen, h2, h3);
        let nat_c = nat_arc.clone();
        assert(nat_c == nat_arc);
        let supp = SuppScan { skeys: c.s_keys, snk: c.s_nks, ns: c.ns, slo, shi, base: sbase, nat_keys: c.n_keys, nn: c.nn,
            nat_ok: nat_c, nmap: nmap.clone() };
        let task = ScanTask1 { p0, p1, p2, p3, supp };
        let ghost before = tasks@;
        let ghost pr0 = pr@;
        let ghost sr0 = sr@;
        tasks.push(task);
        pr.push((plo, h0));
        pr.push((h0, h1));
        pr.push((h1, h2));
        pr.push((h2, h3));
        sr.push((slo, shi));
        proof {
            assert(task.supp.wf());
            assert(task.pre());
            assert forall|i: int| 0 <= i < tasks@.len() implies {
                let tk = #[trigger] tasks@[i];
                &&& tk.pre()
                &&& part_lane_of(g, tk.p0, pr@[4 * i]) && part_lane_of(g, tk.p1, pr@[4 * i + 1])
                &&& part_lane_of(g, tk.p2, pr@[4 * i + 2]) && part_lane_of(g, tk.p3, pr@[4 * i + 3])
                &&& tk.supp == (SuppScan { skeys: c.s_keys, snk: c.s_nks, ns: c.ns, slo: sr@[i].0, shi: sr@[i].1, base: sbase,
                    nat_keys: c.n_keys, nn: c.nn, nat_ok: nat_arc, nmap })
            } by {
                if i < t {
                    assert(tasks@[i] == before[i] && sr@[i] == sr0[i]);
                    assert(pr@[4 * i] == pr0[4 * i] && pr@[4 * i + 1] == pr0[4 * i + 1]);
                    assert(pr@[4 * i + 2] == pr0[4 * i + 2] && pr@[4 * i + 3] == pr0[4 * i + 3]);
                }
            }
            assert forall|j: int| 0 < j < pr@.len() implies #[trigger] pr@[j].0 == pr@[j - 1].1 by {
                if j < 4 * t { assert(pr@[j] == pr0[j] && pr@[j - 1] == pr0[j - 1]); }
            }
            assert forall|i: int| 0 < i < sr@.len() implies #[trigger] sr@[i].0 == sr@[i - 1].1 by {
                if i < t { assert(sr@[i] == sr0[i] && sr@[i - 1] == sr0[i - 1]); }
            }
        }
        plo = h3;
        slo = shi;
        t = t + 1;
    }
    let ghost tg = tasks@;
    let ghost mut tg_rest = tasks@;
    // A single task runs on the calling thread: no spawn, and the caller stays busy.
    let outs = if nt == 1 {
        let mut tasks = tasks;
        let only = tasks.pop().unwrap();
        assert(only == tg[0]);
        let o = only.run();
        let mut outs: Vec<ScanOut1> = Vec::new();
        outs.push(o);
        outs
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(e) => return Err(e),
        }
    };
    // Lanes whose buffer overflowed are rescanned in parallel, with room for every row.
    let mut redo: Vec<PartRedo> = Vec::new();
    let mut rr: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            cols_ok(*c, sv),
            nt == tg.len(), i <= nt, 1 <= nt,
            outs@.len() == nt,
            forall|j: int| 0 <= j < nt ==> #[trigger] tg[j].post(outs@[j]),
            tasks1_ok(*c, v, suffix, nat_arc, nmap, sbase, tg, pr@, sr@),
            g == global_part_scan(*c, v, suffix),
            slen == suffix@.len(),
            part_redo_ok(g, redo@, rr@),
        decreases nt - i,
    {
        let o = &outs[i];
        let ghost task = tg[i as int];
        let r0 = pr[4 * i];
        let r1 = pr[4 * i + 1];
        let r2 = pr[4 * i + 2];
        let r3 = pr[4 * i + 3];
        push_part_redo(c, v, suffix, slen, r0.0, r0.1, o.o0.complete, &mut redo, &mut rr, Ghost(task.p0));
        push_part_redo(c, v, suffix, slen, r1.0, r1.1, o.o1.complete, &mut redo, &mut rr, Ghost(task.p1));
        push_part_redo(c, v, suffix, slen, r2.0, r2.1, o.o2.complete, &mut redo, &mut rr, Ghost(task.p2));
        push_part_redo(c, v, suffix, slen, r3.0, r3.1, o.o3.complete, &mut redo, &mut rr, Ghost(task.p3));
        i = i + 1;
    }
    let ghost rtg = redo@;
    let mut ro = match run_rounds(redo, nt, dispatch) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    proof {
        assert forall|r: int| 0 <= r < ro@.len() implies (#[trigger] ro@[r]).0.wf()
            && (ro@[r].1 ==> (PartScan { lo: rr@[r].0, hi: rr@[r].1, ..g }).covers(rr@[r].1 as int, ro@[r].0.view())) by {
            assert(rtg[r].post(ro@[r]));
        }
    }
    // Merge in task order.
    let mut outs = outs;
    let mut qkeys: Vec<i64> = Vec::with_capacity(np_fast / 128);
    let mut flags: Vec<bool> = Vec::with_capacity(c.ns);
    let mut dense = true;
    let mut nflag: usize = 0;
    let mut i: usize = 0;
    proof {
        assert(g.covers(0, Seq::<i64>::empty()));
    }
    while i < nt
        invariant
            cols_ok(*c, sv),
            nt == tg.len(), i <= nt, 1 <= nt,
            outs@.len() == nt - i,
            tg_rest == tg.subrange(i as int, nt as int),
            forall|j: int| 0 <= j < outs@.len() ==> #[trigger] tg_rest[j].post(outs@[j]),
            tasks1_ok(*c, v, suffix, nat_arc, nmap, sbase, tg, pr@, sr@),
            (*nat_arc)@ == nat_ok@,
            pr@[0].0 == 0 && sr@[0].0 == 0,
            pr@[4 * nt - 1].1 == np_fast && sr@[nt - 1].1 == c.ns,
            np_fast == (if fast { c.np } else { 0 }),
            g == global_part_scan(*c, v, suffix),
            slen == suffix@.len(),
            g.covers(if i == 0 { 0 } else { pr@[4 * i - 1].1 as int }, qkeys@),
            part_redo_outs(g, ro@, rr@),
            flags@.len() == (if i == 0 { 0 } else { sr@[i - 1].1 as int }),
            flags@.len() <= c.ns,
            nflag <= flags@.len(),
            forall|b: int| 0 <= b < flags@.len() ==> #[trigger] flags@[b] == supp_in_region(c.s_nks@, c.n_keys@, nat_ok@, b),
            dense ==> forall|b: int| 0 <= b < flags@.len() ==> #[trigger] c.s_keys@[b] == sbase + b,
            sbase == c.s_keys@[0],
        decreases nt - i,
    {
        let ghost outs0 = outs@;
        let o = outs.remove(0);
        let ghost task = tg[i as int];
        assert(tg_rest[0] == task);
        assert(task.post(o));
        proof {
            assert forall|j: int| 0 <= j < outs@.len() implies #[trigger] tg_rest.drop_first()[j].post(outs@[j]) by {
                assert(outs@[j] == outs0[j + 1]);
                assert(tg_rest.drop_first()[j] == tg_rest[j + 1]);
            }
            tg_rest = tg_rest.drop_first();
            assert(tg_rest =~= tg.subrange(i + 1, nt as int));
            if i > 0 { assert(pr@[4 * i].0 == pr@[4 * i - 1].1); }
            assert(pr@[4 * i + 1].0 == pr@[4 * i].1);
            assert(pr@[4 * i + 2].0 == pr@[4 * i + 1].1);
            assert(pr@[4 * i + 3].0 == pr@[4 * i + 2].1);
        }
        let ScanOut1 { o0, o1, o2, o3, flags: of, dense: od, nflag: onf } = o;
        // Part keys of the lanes.
        let r0 = pr[4 * i];
        let r1 = pr[4 * i + 1];
        let r2 = pr[4 * i + 2];
        let r3 = pr[4 * i + 3];
        append_part_lane(c, v, suffix, slen, r0.0, r0.1, o0, &mut qkeys, &mut rr, &mut ro, Ghost(task.p0));
        append_part_lane(c, v, suffix, slen, r1.0, r1.1, o1, &mut qkeys, &mut rr, &mut ro, Ghost(task.p1));
        append_part_lane(c, v, suffix, slen, r2.0, r2.1, o2, &mut qkeys, &mut rr, &mut ro, Ghost(task.p2));
        append_part_lane(c, v, suffix, slen, r3.0, r3.1, o3, &mut qkeys, &mut rr, &mut ro, Ghost(task.p3));
        // Supplier flags of the range.
        let ghost f0 = flags@;
        let mut f = of;
        let ghost fv = f@;
        proof {
            assert(task.supp.done(f@, od));
            assert(task.supp.slo == f0.len()) by { if i > 0 { assert(sr@[i as int].0 == sr@[i - 1].1); } }
        }
        if !od {
            dense = false;
        }
        nflag = nflag + onf;
        flags.append(&mut f);
        proof {
            let s = task.supp;
            assert forall|b: int| 0 <= b < flags@.len() implies #[trigger] flags@[b] == supp_in_region(c.s_nks@, c.n_keys@, nat_ok@, b) by {
                if b >= f0.len() {
                    assert(flags@[b] == fv[b - f0.len()]);
                    assert(fv[b - s.slo] == supp_in_region(s.snk@, s.nat_keys@, s.nat_ok@, b));
                } else {
                    assert(flags@[b] == f0[b]);
                }
            }
            if dense {
                assert forall|b: int| 0 <= b < flags@.len() implies #[trigger] c.s_keys@[b] == sbase + b by {
                    if b >= f0.len() {
                        assert(s.skeys@[b] == s.base + b);
                    } else {
                        assert(f0.len() > b);
                    }
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|b: int| 0 <= b < supp_n(sv) implies #[trigger] flags@[b] == supp_in_reg(sv, rp, b) by {
            lemma_supp_flags(sv, rp, nat_ok@, b);
        }
        if fast {
            assert(g.covers(c.np as int, qkeys@));
            assert forall|a: int| 0 <= a < part_n(sv) implies #[trigger] like_res(p_type(sv, a), pat) is Ok by {
                lemma_part_hit_fast(*c, sv, v, pat, suffix, a);
            }
            assert forall|k: i64| (exists|j: int| 0 <= j < qkeys@.len() && #[trigger] qkeys@[j] == k) <==> qual_key(sv, v as int, pat, k as int) by {
                if exists|j: int| 0 <= j < qkeys@.len() && #[trigger] qkeys@[j] == k {
                    let j = choose|j: int| 0 <= j < qkeys@.len() && #[trigger] qkeys@[j] == k;
                    assert(g.sourced(c.np as int, qkeys@[j]));
                    let x = choose|x: int| g.lo <= x < c.np && #[trigger] g.hit(x) && g.keys@[x] == qkeys@[j];
                    lemma_part_hit_fast(*c, sv, v, pat, suffix, x);
                    assert(p_keys(sv)[x] == k);
                }
                if qual_key(sv, v as int, pat, k as int) {
                    let x = choose|x: int| 0 <= x < part_n(sv) && #[trigger] p_keys(sv)[x] == k as int && part_ok(sv, v as int, pat, x);
                    lemma_part_hit_fast(*c, sv, v, pat, suffix, x);
                    assert(g.hit(x));
                    assert(listed(qkeys@, g.keys@[x]));
                }
            }
        }
    }
    Ok(Phase1 { qkeys, flags, dense, nflag })
}

// ------------------------------------------------------------------------------------------ phase 2 (parallel)

/// The partsupp scan over all partsupp rows (`lo = 0`).
pub open spec fn global_ps_scan(c: Cols, set: Arc<KeySet>, flags: Arc<Vec<bool>>, smap: Arc<FlagMap>) -> PsScan {
    PsScan { pkeys: c.ps_pkeys, skeys: c.ps_skeys, costs: c.ps_costs, nps: c.nps, lo: 0, hi: c.nps, set,
        supp_keys: c.s_keys, supp_acct: c.s_accts, ns: c.ns, smap, flags }
}

/// The hits' fields, one vector per field.
pub struct HitVecs {
    pub c: Vec<usize>,
    pub b: Vec<usize>,
    pub pk: Vec<i64>,
    pub cost: Vec<i128>,
    pub acct: Vec<i128>,
}

pub open spec fn hv_seqs(h: HitVecs) -> HitSeqs {
    HitSeqs { c: h.c@, b: h.b@, pk: h.pk@, cost: h.cost@, acct: h.acct@ }
}

/// The field vectors of `h` have one length.
pub open spec fn hv_wf(h: HitVecs) -> bool {
    h.b@.len() == h.c@.len() && h.pk@.len() == h.c@.len() && h.cost@.len() == h.c@.len() && h.acct@.len() == h.c@.len()
}

/// The lanes `ls` hold, in increasing row order (within and across lanes), exactly the hit rows of `g` below `end`
/// with their fields (empty row ranges leave no lane).
pub open spec fn lanes_upto(g: PsScan, ls: Seq<HitVecs>, end: int) -> bool {
    &&& forall|j: int| 0 <= j < ls.len() ==> hv_wf(#[trigger] ls[j])
    &&& forall|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].c@.len() ==> #[trigger] g.seq_fields_ok(hv_seqs(ls[j]), end, i)
    &&& forall|j: int, i1: int, i2: int| 0 <= j < ls.len() && 0 <= i1 < i2 < ls[j].c@.len()
        ==> #[trigger] ls[j].c@[i1] < #[trigger] ls[j].c@[i2]
    &&& forall|j1: int, j2: int, i1: int, i2: int| 0 <= j1 < j2 < ls.len() && 0 <= i1 < ls[j1].c@.len() && 0 <= i2 < ls[j2].c@.len()
        ==> #[trigger] ls[j1].c@[i1] < #[trigger] ls[j2].c@[i2]
    &&& forall|c: int| 0 <= c < end && #[trigger] g.hit(c) ==> row_from(ls, ls.len() as int, c)
}

/// A lane over `[lo, hi)` extends the lanes below `lo` (an empty one is left out).
pub proof fn lemma_lanes_push(g: PsScan, ls: Seq<HitVecs>, lo: int, hi: int, s: PsScan, h: HitVecs)
    requires
        lanes_upto(g, ls, lo),
        g.lo == 0,
        s == (PsScan { lo: s.lo, hi: s.hi, ..g }),
        s.lo as int == lo, s.hi as int == hi,
        0 <= lo <= hi,
        s.covers_seqs(hi, hv_seqs(h)),
    ensures
        h.c@.len() > 0 ==> lanes_upto(g, ls.push(h), hi),
        h.c@.len() == 0 ==> lanes_upto(g, ls, hi),
{
    let hs = hv_seqs(h);
    assert forall|i: int| 0 <= i < hs.c.len() implies #[trigger] g.seq_fields_ok(hs, hi, i) by {
        assert(s.seq_fields_ok(hs, hi, i));
    }
    if h.c@.len() > 0 {
        let l2 = ls.push(h);
        let n = ls.len() as int;
        assert forall|j: int| 0 <= j < l2.len() implies hv_wf(#[trigger] l2[j]) by {
            if j < n { assert(l2[j] == ls[j]); }
        }
        assert forall|j: int, i: int| 0 <= j < l2.len() && 0 <= i < l2[j].c@.len() implies #[trigger] g.seq_fields_ok(hv_seqs(l2[j]), hi, i) by {
            if j < n {
                assert(l2[j] == ls[j]);
                assert(g.seq_fields_ok(hv_seqs(ls[j]), lo, i));
            }
        }
        assert forall|j: int, i1: int, i2: int| 0 <= j < l2.len() && 0 <= i1 < i2 < l2[j].c@.len()
            implies #[trigger] l2[j].c@[i1] < #[trigger] l2[j].c@[i2] by {
            if j < n { assert(l2[j] == ls[j]); }
        }
        assert forall|j1: int, j2: int, i1: int, i2: int| 0 <= j1 < j2 < l2.len() && 0 <= i1 < l2[j1].c@.len() && 0 <= i2 < l2[j2].c@.len()
            implies #[trigger] l2[j1].c@[i1] < #[trigger] l2[j2].c@[i2] by {
            assert(j1 < n);
            assert(l2[j1] == ls[j1]);
            assert(0 <= i1 < ls[j1].c@.len());
            assert(g.seq_fields_ok(hv_seqs(ls[j1]), lo, i1));
            assert(ls[j1].c@[i1] < lo);
            if j2 < n {
                assert(l2[j2] == ls[j2]);
                assert(ls[j1].c@[i1] < ls[j2].c@[i2]);
            } else {
                assert(l2[j2] == h);
                assert(s.seq_fields_ok(hs, hi, i2));
                assert(h.c@[i2] >= lo);
            }
        }
        assert forall|c: int| 0 <= c < hi && #[trigger] g.hit(c) implies row_from(l2, l2.len() as int, c) by {
            if c < lo {
                assert(row_from(ls, ls.len() as int, c));
                let (j, i) = choose|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].c@.len() && #[trigger] ls[j].c@[i] as int == c;
                assert(l2[j] == ls[j]);
                assert(l2[j].c@[i] as int == c);
            } else {
                assert(s.hit(c));
                let i = choose|i: int| 0 <= i < hs.c.len() && hs.c[i] == c;
                assert(l2[n] == h);
                assert(l2[n].c@[i] as int == c);
            }
        }
    } else {
        assert forall|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].c@.len() implies #[trigger] g.seq_fields_ok(hv_seqs(ls[j]), hi, i) by {
            assert(g.seq_fields_ok(hv_seqs(ls[j]), lo, i));
        }
        assert forall|c: int| 0 <= c < hi && #[trigger] g.hit(c) implies row_from(ls, ls.len() as int, c) by {
            if c >= lo {
                assert(s.hit(c));
                assert(exists|i: int| 0 <= i < hs.c.len() && hs.c[i] == c);
            }
        }
    }
}

/// The number of hits of the lanes (saturating).
pub fn lanes_total(ls: &Vec<HitVecs>) -> (t: usize) {
    let mut t: usize = 0;
    let mut j: usize = 0;
    while j < ls.len()
        decreases ls.len() - j,
    {
        t = add_sat(t, ls[j].c.len());
        j = j + 1;
    }
    t
}

/// Row `x` is an entry of one of the first `j` lanes of `all`.
pub open spec fn row_from(all: Seq<HitVecs>, j: int, x: int) -> bool {
    exists|j1: int, i1: int| 0 <= j1 < j && 0 <= i1 < all[j1].c@.len() && #[trigger] all[j1].c@[i1] as int == x
}

/// Row `x` is listed in `hc`.
pub open spec fn row_in(hc: Seq<usize>, x: usize) -> bool {
    exists|k: int| 0 <= k < hc.len() && #[trigger] hc[k] == x
}

/// `hs` lists, in increasing row order, exactly the entries of the first `j` lanes of `all`, with their fields.
pub open spec fn merged_upto(g: PsScan, end: int, all: Seq<HitVecs>, j: int, hs: HitSeqs) -> bool {
    &&& hs.wf()
    &&& forall|k: int| 0 <= k < hs.c.len() ==> #[trigger] g.seq_fields_ok(hs, end, k)
    &&& forall|k1: int, k2: int| 0 <= k1 < k2 < hs.c.len() ==> hs.c[k1] < hs.c[k2]
    &&& forall|k: int| 0 <= k < hs.c.len() ==> #[trigger] row_from(all, j, hs.c[k] as int)
    &&& forall|j1: int, i1: int| 0 <= j1 < j && 0 <= i1 < all[j1].c@.len() ==> #[trigger] row_in(hs.c, all[j1].c@[i1])
}

proof fn lemma_merge_fields(g: PsScan, end: int, hs: HitSeqs, lv: HitVecs)
    requires
        hs.wf(), hv_wf(lv),
        forall|k: int| 0 <= k < hs.c.len() ==> #[trigger] g.seq_fields_ok(hs, end, k),
        forall|i: int| 0 <= i < lv.c@.len() ==> #[trigger] g.seq_fields_ok(hv_seqs(lv), end, i),
    ensures
        hs.concat(hv_seqs(lv)).wf(),
        forall|k: int| 0 <= k < hs.concat(hv_seqs(lv)).c.len() ==> #[trigger] g.seq_fields_ok(hs.concat(hv_seqs(lv)), end, k),
{
    let h2 = hs.concat(hv_seqs(lv));
    let m = hs.c.len() as int;
    assert forall|k: int| 0 <= k < h2.c.len() implies #[trigger] g.seq_fields_ok(h2, end, k) by {
        if k < m {
            assert(g.seq_fields_ok(hs, end, k));
            assert(h2.c[k] == hs.c[k] && h2.b[k] == hs.b[k] && h2.pk[k] == hs.pk[k] && h2.cost[k] == hs.cost[k] && h2.acct[k] == hs.acct[k]);
        } else {
            assert(g.seq_fields_ok(hv_seqs(lv), end, k - m));
            assert(h2.c[k] == lv.c@[k - m] && h2.b[k] == lv.b@[k - m] && h2.pk[k] == lv.pk@[k - m]);
            assert(h2.cost[k] == lv.cost@[k - m] && h2.acct[k] == lv.acct@[k - m]);
        }
    }
}

proof fn lemma_merge_rows(g: PsScan, end: int, all: Seq<HitVecs>, j: int, hs: HitSeqs)
    requires
        0 <= j < all.len(),
        merged_upto(g, end, all, j, hs),
        hv_wf(all[j]),
        forall|i: int| 0 <= i < all[j].c@.len() ==> #[trigger] g.seq_fields_ok(hv_seqs(all[j]), end, i),
        forall|i1: int, i2: int| 0 <= i1 < i2 < all[j].c@.len() ==> #[trigger] all[j].c@[i1] < #[trigger] all[j].c@[i2],
        forall|j1: int, i1: int, i2: int| 0 <= j1 < j && 0 <= i1 < all[j1].c@.len() && 0 <= i2 < all[j].c@.len()
            ==> #[trigger] all[j1].c@[i1] < #[trigger] all[j].c@[i2],
    ensures merged_upto(g, end, all, j + 1, hs.concat(hv_seqs(all[j]))),
{
    let lv = all[j];
    lemma_merge_fields(g, end, hs, lv);
    let h2 = hs.concat(hv_seqs(lv));
    let m = hs.c.len() as int;
    assert(h2.c == hs.c + lv.c@);
    assert forall|k1: int, k2: int| 0 <= k1 < k2 < h2.c.len() implies h2.c[k1] < h2.c[k2] by {
        if k2 < m {
            assert(h2.c[k1] == hs.c[k1] && h2.c[k2] == hs.c[k2]);
        } else if k1 >= m {
            assert(h2.c[k1] == lv.c@[k1 - m] && h2.c[k2] == lv.c@[k2 - m]);
            assert(all[j].c@[k1 - m] < all[j].c@[k2 - m]);
        } else {
            assert(row_from(all, j, hs.c[k1] as int));
            let (j1, i1) = choose|j1: int, i1: int| 0 <= j1 < j && 0 <= i1 < all[j1].c@.len() && #[trigger] all[j1].c@[i1] as int == hs.c[k1] as int;
            assert(h2.c[k1] == hs.c[k1]);
            assert(h2.c[k2] == all[j].c@[k2 - m]);
            assert(all[j1].c@[i1] < all[j].c@[k2 - m]);
        }
    }
    assert forall|k: int| 0 <= k < h2.c.len() implies #[trigger] row_from(all, j + 1, h2.c[k] as int) by {
        if k < m {
            assert(row_from(all, j, hs.c[k] as int));
            let (j1, i1) = choose|j1: int, i1: int| 0 <= j1 < j && 0 <= i1 < all[j1].c@.len() && #[trigger] all[j1].c@[i1] as int == hs.c[k] as int;
            assert(h2.c[k] == hs.c[k]);
        } else {
            assert(h2.c[k] == all[j].c@[k - m]);
        }
    }
    assert forall|j1: int, i1: int| 0 <= j1 < j + 1 && 0 <= i1 < all[j1].c@.len() implies #[trigger] row_in(h2.c, all[j1].c@[i1]) by {
        if j1 < j {
            assert(row_in(hs.c, all[j1].c@[i1]));
            let k = choose|k: int| 0 <= k < hs.c.len() && #[trigger] hs.c[k] == all[j1].c@[i1];
            assert(h2.c[k] == hs.c[k]);
        } else {
            assert(h2.c[m + i1] == all[j].c@[i1]);
        }
    }
}

/// The lanes merged into one set of field vectors, in lane order (the hits of all lanes, in increasing row order).
pub fn merge_lanes(ls: &Vec<HitVecs>, Ghost(g): Ghost<PsScan>, Ghost(end): Ghost<int>) -> (h: HitVecs)
    requires lanes_upto(g, ls@, end), g.lo == 0,
    ensures g.covers_seqs(end, hv_seqs(h)),
{
    let cap = lanes_total(ls);
    let mut h = HitVecs { c: Vec::with_capacity(cap), b: Vec::with_capacity(cap), pk: Vec::with_capacity(cap),
        cost: Vec::with_capacity(cap), acct: Vec::with_capacity(cap) };
    let ghost all = ls@;
    let mut j: usize = 0;
    let n = ls.len();
    proof { assert(merged_upto(g, end, all, 0, hv_seqs(h))); }
    while j < n
        invariant
            lanes_upto(g, all, end), g.lo == 0,
            n == all.len(), j <= n, all == ls@,
            merged_upto(g, end, all, j as int, hv_seqs(h)),
        decreases n - j,
    {
        let lane = &ls[j];
        let ghost h0 = hv_seqs(h);
        let ghost lv = *lane;
        proof { assert(lv == all[j as int]); assert(hv_wf(lv)); }
        h.c.extend_from_slice(lane.c.as_slice());
        h.b.extend_from_slice(lane.b.as_slice());
        h.pk.extend_from_slice(lane.pk.as_slice());
        h.cost.extend_from_slice(lane.cost.as_slice());
        h.acct.extend_from_slice(lane.acct.as_slice());
        proof {
            let m = h0.c.len() as int;
            assert forall|i: int| 0 <= i < lv.c@.len() implies h.c@[m + i] == lv.c@[i] && h.b@[m + i] == lv.b@[i] && h.pk@[m + i] == lv.pk@[i]
                && h.cost@[m + i] == lv.cost@[i] && h.acct@[m + i] == lv.acct@[i] by {
                assert(cloned(lv.c@[i], h.c@[m + i]));
                assert(cloned(lv.b@[i], h.b@[m + i]));
                assert(cloned(lv.pk@[i], h.pk@[m + i]));
                assert(cloned(lv.cost@[i], h.cost@[m + i]));
                assert(cloned(lv.acct@[i], h.acct@[m + i]));
            }
            assert(h.c@ =~= h0.c + lv.c@);
            assert(h.b@ =~= h0.b + lv.b@);
            assert(h.pk@ =~= h0.pk + lv.pk@);
            assert(h.cost@ =~= h0.cost + lv.cost@);
            assert(h.acct@ =~= h0.acct + lv.acct@);
            assert(hv_seqs(h) == h0.concat(hv_seqs(lv)));
            assert(hv_wf(all[j as int]));
            assert forall|i: int| 0 <= i < all[j as int].c@.len() implies #[trigger] g.seq_fields_ok(hv_seqs(all[j as int]), end, i) by {}
            assert forall|j1: int, i1: int, i2: int| 0 <= j1 < j && 0 <= i1 < all[j1].c@.len() && 0 <= i2 < all[j as int].c@.len()
                implies #[trigger] all[j1].c@[i1] < #[trigger] all[j as int].c@[i2] by {}
            assert forall|i1: int, i2: int| 0 <= i1 < i2 < all[j as int].c@.len() implies #[trigger] all[j as int].c@[i1] < #[trigger] all[j as int].c@[i2] by {}
            lemma_merge_rows(g, end, all, j as int, h0);
        }
        j = j + 1;
    }
    proof {
        let hs = hv_seqs(h);
        assert forall|c: int| g.lo <= c < end && #[trigger] g.hit(c) implies exists|k: int| 0 <= k < hs.c.len() && hs.c[k] == c by {
            assert(row_from(all, all.len() as int, c));
            let (j1, i1) = choose|j1: int, i1: int| 0 <= j1 < all.len() && 0 <= i1 < all[j1].c@.len() && #[trigger] all[j1].c@[i1] as int == c;
            assert(row_in(hs.c, all[j1].c@[i1]));
            let k = choose|k: int| 0 <= k < hs.c.len() && #[trigger] hs.c[k] == all[j1].c@[i1];
        }
    }
    h
}

/// The lane of `g` over rows `[lo, hi)` with fresh buffers.
pub open spec fn lane_of(g: PsScan, l: PsLane, r: (usize, usize)) -> bool {
    l.pre() && l.scan == (PsScan { lo: r.0, hi: r.1, ..g })
}

/// Phase 2 tasks: task `i` holds lanes `4i .. 4i + 3` of the chained lane ranges `rg`.
pub open spec fn tasks2_ok(g: PsScan, tasks: Seq<PsScanTask>, rg: Seq<(usize, usize)>) -> bool {
    &&& rg.len() == 4 * tasks.len()
    &&& forall|i: int| 0 <= i < tasks.len() ==> {
        let t = #[trigger] tasks[i];
        &&& t.pre()
        &&& lane_of(g, t.l0, rg[4 * i]) && lane_of(g, t.l1, rg[4 * i + 1])
        &&& lane_of(g, t.l2, rg[4 * i + 2]) && lane_of(g, t.l3, rg[4 * i + 3])
    }
    &&& forall|j: int| 0 < j < rg.len() ==> #[trigger] rg[j].0 == rg[j - 1].1
}

/// The hits expected in a lane of `rows` partsupp rows when about `per_mega` hits are expected per 2^20 rows:
/// 1.5 times the expectation plus 64, at most `rows`. `make_lane` raises it to `rows`, so no lane runs out of room.
fn lane_capacity(rows: usize, per_mega: u64) -> (c: usize)
    ensures c <= rows,
{
    let pm = if per_mega > 0x10_0000 { 0x10_0000u64 } else { per_mega };
    if rows > 0xFFFF_FFFF {
        return rows;
    }
    assert(rows * pm <= 0xFFFF_FFFF * 0x10_0000) by (nonlinear_arith) requires rows <= 0xFFFF_FFFF, pm <= 0x10_0000;
    let prod: u128 = rows as u128 * pm as u128;
    let e: u128 = prod / 0x10_0000u128;
    assert(e <= rows) by (nonlinear_arith) requires pm <= 0x10_0000, prod == rows * pm, e == prod / 0x10_0000;
    let c = e + e / 2 + 64;
    if c > rows as u128 { rows } else { c as usize }
}

/// Task counts from which each phase-2 task scans one lane only.
pub const LANE_TASKS: usize = 16;

/// The next lane range after `lo`: `chunk` rows, or the rest for the last lane.
fn next_hi(lo: usize, n: usize, chunk: usize, last: bool) -> (hi: usize)
    requires lo <= n,
    ensures lo <= hi <= n, last ==> hi == n,
{
    if last { n } else if n - lo > chunk { lo + chunk } else { n }
}

/// A lane of `g` over `[lo, hi)` whose hit buffers (allocated by its task, growing with its hits) have room for every
/// row.
fn make_lane(c: &Cols, set: &Arc<KeySet>, flags: &Arc<Vec<bool>>, smap: &Arc<FlagMap>, lo: usize, hi: usize, est: u64,
    Ghost(g): Ghost<PsScan>) -> (l: PsLane)
    requires
        lo <= hi <= c.nps,
        g == global_ps_scan(*c, *set, *flags, *smap),
        g.wf(),
    ensures lane_of(g, l, (lo, hi)),
{
    let set_c = set.clone();
    let flags_c = flags.clone();
    let scan = PsScan { pkeys: c.ps_pkeys, skeys: c.ps_skeys, costs: c.ps_costs, nps: c.nps, lo, hi, set: set_c,
        supp_keys: c.s_keys, supp_acct: c.s_accts, ns: c.ns, smap: smap.clone(), flags: flags_c };
    PsLane { scan, cap: zeroed_cap(lane_capacity(hi - lo, est), hi - lo) }
}

pub fn add_sat(a: usize, b: usize) -> usize {
    if a > usize::MAX - b { usize::MAX } else { a + b }
}

/// The rescan tasks `redo` scan the ranges `rr` of the global partsupp scan `g`.
pub open spec fn ps_redo_ok(g: PsScan, redo: Seq<PsRedo>, rr: Seq<(usize, usize)>) -> bool {
    &&& redo.len() == rr.len()
    &&& forall|r: int| 0 <= r < redo.len() ==> (#[trigger] redo[r]).pre() && redo[r].scan == (PsScan { lo: rr[r].0, hi: rr[r].1, ..g })
}

/// The rescan outputs `ro` of the ranges `rr` of the global partsupp scan `g`.
pub open spec fn ps_redo_outs(g: PsScan, ro: Seq<(Hits, bool)>, rr: Seq<(usize, usize)>) -> bool {
    &&& ro.len() == rr.len()
    &&& forall|r: int| 0 <= r < ro.len() ==> (#[trigger] ro[r]).0.wf()
        && (ro[r].1 ==> (PsScan { lo: rr[r].0, hi: rr[r].1, ..g }).covers(rr[r].1 as int, ro[r].0))
}

/// Queue a rescan of partsupp lane `[lo, hi)` when its buffers overflowed (`complete == false`).
fn push_ps_redo(c: &Cols, set: &Arc<KeySet>, flags: &Arc<Vec<bool>>, smap: &Arc<FlagMap>, lo: usize, hi: usize, complete: bool,
    redo: &mut Vec<PsRedo>, rr: &mut Vec<(usize, usize)>, Ghost(g): Ghost<PsScan>, Ghost(l): Ghost<PsLane>)
    requires
        g == global_ps_scan(*c, *set, *flags, *smap),
        g.wf(),
        lane_of(g, l, (lo, hi)),
        ps_redo_ok(g, old(redo)@, old(rr)@),
    ensures ps_redo_ok(g, final(redo)@, final(rr)@),
{
    if !complete {
        let scan = PsScan { pkeys: c.ps_pkeys, skeys: c.ps_skeys, costs: c.ps_costs, nps: c.nps, lo, hi,
            set: set.clone(), supp_keys: c.s_keys, supp_acct: c.s_accts, ns: c.ns, smap: smap.clone(), flags: flags.clone() };
        assert(scan == l.scan);
        let t = PsRedo { scan };
        let ghost r0 = redo@;
        let ghost q0 = rr@;
        redo.push(t);
        rr.push((lo, hi));
        proof {
            assert forall|r: int| 0 <= r < redo@.len() implies (#[trigger] redo@[r]).pre()
                && redo@[r].scan == (PsScan { lo: rr@[r].0, hi: rr@[r].1, ..g }) by {
                if r < r0.len() { assert(redo@[r] == r0[r]); assert(rr@[r] == q0[r]); }
            }
        }
    }
}

/// Append the hits of lane `[lo, hi)` (rescanned with room for every row when incomplete) to `h`.
fn append_lane(c: &Cols, set: &Arc<KeySet>, flags: &Arc<Vec<bool>>, smap: &Arc<FlagMap>, lo: usize, hi: usize,
    o: PsLaneOut, h: &mut Vec<HitVecs>, rr: &mut Vec<(usize, usize)>, ro: &mut Vec<(Hits, bool)>, Ghost(g): Ghost<PsScan>,
    Ghost(l): Ghost<PsLane>)
    requires
        g == global_ps_scan(*c, *set, *flags, *smap),
        g.wf(),
        lane_of(g, l, (lo, hi)),
        lane_post(l, o),
        lanes_upto(g, old(h)@, lo as int),
        ps_redo_outs(g, old(ro)@, old(rr)@),
    ensures
        lanes_upto(g, final(h)@, hi as int),
        ps_redo_outs(g, final(ro)@, final(rr)@),
{
    let mut got: Option<Hits> = None;
    if !o.complete && ro.len() > 0 && rr[0].0 == lo && rr[0].1 == hi {
        let ghost o0 = ro@;
        let ghost q0 = rr@;
        let (hh, ok) = ro.remove(0);
        let _ = rr.remove(0);
        proof {
            assert((hh, ok) == o0[0]);
            assert forall|r: int| 0 <= r < ro@.len() implies (#[trigger] ro@[r]).0.wf()
                && (ro@[r].1 ==> (PsScan { lo: rr@[r].0, hi: rr@[r].1, ..g }).covers(rr@[r].1 as int, ro@[r].0)) by {
                assert(ro@[r] == o0[r + 1]);
                assert(rr@[r] == q0[r + 1]);
            }
        }
        if ok {
            got = Some(hh);
        }
    }
    let hits = if o.complete {
        o.hits
    } else if got.is_some() {
        match got { Some(hh) => hh, None => { vstd::pervasive::unreached() } }
    } else {
        let scan = PsScan { pkeys: c.ps_pkeys, skeys: c.ps_skeys, costs: c.ps_costs, nps: c.nps, lo, hi,
            set: set.clone(), supp_keys: c.s_keys, supp_acct: c.s_accts, ns: c.ns, smap: smap.clone(), flags: flags.clone() };
        assert(scan == l.scan);
        let (hh, done) = scan.run_scan(Hits::new(hi - lo));
        assert(done);
        hh
    };
    proof {
        assert(l.scan.covers(hi as int, hits));
        lemma_covers_seqs(l.scan, hi as int, hits);
    }
    let Hits { c: hc, b: hb, pk: hk, cost: hco, acct: hac } = hits;
    let lane = HitVecs { c: hc.into_vec(), b: hb.into_vec(), pk: hk.into_vec(), cost: hco.into_vec(), acct: hac.into_vec() };
    proof {
        assert(hv_seqs(lane) == hit_seqs(hits));
        lemma_lanes_push(g, h@, lo as int, hi as int, l.scan, lane);
    }
    if lane.c.len() > 0 {
        h.push(lane);
    }
}

/// Scan the partsupp rows in parallel: every hit with its fields, in row order.
pub fn phase2(c: &Cols, Ghost(sv): Ghost<StoresView>, set: Arc<KeySet>, flags: Arc<Vec<bool>>, smap: Arc<FlagMap>, est: u64,
    workers: usize, dispatch: &mut Dispatch) -> (r: Result<Vec<HitVecs>, WorkerFailure>)
    requires
        cols_ok(*c, sv),
        1 <= workers <= MAX_WORKERS,
        c.nps >= 1, c.ns >= 1,
        set.wf(),
        flags@.len() == c.ns,
        keys_unique(s_keys(sv)),
        smap.wf(s_keys(sv), flags@),
    ensures r matches Ok(h) ==> lanes_upto(global_ps_scan(*c, set, flags, smap), h@, c.nps as int),
{
    let nt = workers;
    let nl = 4 * nt;
    let chunk = if c.nps / nl == 0 { 1 } else { c.nps / nl };
    let tchunk = if c.nps / nt == 0 { 1 } else { c.nps / nt };
    // Batch rows: long batches when one task scans everything; short ones keep the per-task buffers small.
    let bs = if nt == 1 { PS_BATCH_SOLO } else { PS_BATCH };
    assert(0 < bs && bs % BLOCK == 0);
    let ghost g = global_ps_scan(*c, set, flags, smap);
    proof {
        assert(g.wf());
    }
    let mut tasks: Vec<PsScanTask> = Vec::new();
    let mut rg: Vec<(usize, usize)> = Vec::new();
    let mut lo: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv),
            nt == workers, 1 <= nt <= MAX_WORKERS,
            t <= nt,
            lo <= c.nps,
            tasks@.len() == t,
            g == global_ps_scan(*c, set, flags, smap),
            g.wf(),
            0 < bs, bs % BLOCK == 0,
            tasks2_ok(g, tasks@, rg@),
            t == 0 ==> lo == 0,
            t > 0 ==> rg@[4 * t - 1].1 == lo && rg@[0].0 == 0,
            t == nt && t > 0 ==> lo == c.nps,
        decreases nt - t,
    {
        let last = t + 1 == nt;
        // Four lanes per task keep four memory streams in flight on one thread; with many tasks the scan is bound
        // by the memory bandwidth instead, so lane 0 takes the whole task range.
        let (h0, h1, h2, h3) = if nt < LANE_TASKS {
            let h0 = next_hi(lo, c.nps, chunk, false);
            let h1 = next_hi(h0, c.nps, chunk, false);
            let h2 = next_hi(h1, c.nps, chunk, false);
            (h0, h1, h2, next_hi(h2, c.nps, chunk, last))
        } else {
            let h0 = next_hi(lo, c.nps, tchunk, last);
            (h0, h0, h0, h0)
        };
        let l0 = make_lane(c, &set, &flags, &smap, lo, h0, est, Ghost(g));
        let l1 = make_lane(c, &set, &flags, &smap, h0, h1, est, Ghost(g));
        let l2 = make_lane(c, &set, &flags, &smap, h1, h2, est, Ghost(g));
        let l3 = make_lane(c, &set, &flags, &smap, h2, h3, est, Ghost(g));
        let task = PsScanTask { l0, l1, l2, l3, bs };
        let ghost before = tasks@;
        let ghost rg0 = rg@;
        tasks.push(task);
        rg.push((lo, h0));
        rg.push((h0, h1));
        rg.push((h1, h2));
        rg.push((h2, h3));
        proof {
            assert(task.pre());
            assert forall|i: int| 0 <= i < tasks@.len() implies {
                let tk = #[trigger] tasks@[i];
                &&& tk.pre()
                &&& lane_of(g, tk.l0, rg@[4 * i]) && lane_of(g, tk.l1, rg@[4 * i + 1])
                &&& lane_of(g, tk.l2, rg@[4 * i + 2]) && lane_of(g, tk.l3, rg@[4 * i + 3])
            } by {
                if i < t {
                    assert(tasks@[i] == before[i]);
                    assert(rg@[4 * i] == rg0[4 * i] && rg@[4 * i + 1] == rg0[4 * i + 1]);
                    assert(rg@[4 * i + 2] == rg0[4 * i + 2] && rg@[4 * i + 3] == rg0[4 * i + 3]);
                }
            }
            assert forall|j: int| 0 < j < rg@.len() implies #[trigger] rg@[j].0 == rg@[j - 1].1 by {
                if j < 4 * t { assert(rg@[j] == rg0[j] && rg@[j - 1] == rg0[j - 1]); }
            }
        }
        lo = h3;
        t = t + 1;
    }
    let ghost tg = tasks@;
    // A single task runs on the calling thread: no spawn, and the caller stays busy.
    let outs = if nt == 1 {
        let mut tasks = tasks;
        let only = tasks.pop().unwrap();
        assert(only == tg[0]);
        let o = only.run();
        let mut outs: Vec<PsOut4> = Vec::new();
        outs.push(o);
        outs
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(e) => return Err(e),
        }
    };
    // Lanes whose buffers overflowed are rescanned in parallel, with room for every row.
    let mut redo: Vec<PsRedo> = Vec::new();
    let mut rr: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            cols_ok(*c, sv),
            nt == tg.len(), i <= nt, 1 <= nt,
            outs@.len() == nt,
            forall|j: int| 0 <= j < nt ==> #[trigger] tg[j].post(outs@[j]),
            g == global_ps_scan(*c, set, flags, smap),
            g.wf(),
            tasks2_ok(g, tg, rg@),
            ps_redo_ok(g, redo@, rr@),
        decreases nt - i,
    {
        let o = &outs[i];
        let ghost task = tg[i as int];
        let r0 = rg[4 * i];
        let r1 = rg[4 * i + 1];
        let r2 = rg[4 * i + 2];
        let r3 = rg[4 * i + 3];
        push_ps_redo(c, &set, &flags, &smap, r0.0, r0.1, o.o0.complete, &mut redo, &mut rr, Ghost(g), Ghost(task.l0));
        push_ps_redo(c, &set, &flags, &smap, r1.0, r1.1, o.o1.complete, &mut redo, &mut rr, Ghost(g), Ghost(task.l1));
        push_ps_redo(c, &set, &flags, &smap, r2.0, r2.1, o.o2.complete, &mut redo, &mut rr, Ghost(g), Ghost(task.l2));
        push_ps_redo(c, &set, &flags, &smap, r3.0, r3.1, o.o3.complete, &mut redo, &mut rr, Ghost(g), Ghost(task.l3));
        i = i + 1;
    }
    let ghost rtg = redo@;
    let mut ro = match run_rounds(redo, nt, dispatch) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    proof {
        assert forall|r: int| 0 <= r < ro@.len() implies (#[trigger] ro@[r]).0.wf()
            && (ro@[r].1 ==> (PsScan { lo: rr@[r].0, hi: rr@[r].1, ..g }).covers(rr@[r].1 as int, ro@[r].0)) by {
            assert(rtg[r].post(ro@[r]));
        }
    }
    let mut outs = outs;
    let mut h: Vec<HitVecs> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert(h@ =~= Seq::<HitVecs>::empty());
        assert(lanes_upto(g, h@, 0));
    }
    let ghost mut tg_rest = tg;
    while i < nt
        invariant
            cols_ok(*c, sv),
            nt == tg.len(), i <= nt, 1 <= nt,
            outs@.len() == nt - i,
            tg_rest == tg.subrange(i as int, nt as int),
            forall|j: int| 0 <= j < outs@.len() ==> #[trigger] tg_rest[j].post(outs@[j]),
            g == global_ps_scan(*c, set, flags, smap),
            g.wf(),
            tasks2_ok(g, tg, rg@),
            rg@[0].0 == 0,
            rg@[4 * nt - 1].1 == c.nps,
            lanes_upto(g, h@, if i == 0 { 0 } else { rg@[4 * i - 1].1 as int }),
            ps_redo_outs(g, ro@, rr@),
        decreases nt - i,
    {
        let ghost outs0 = outs@;
        let o4 = outs.remove(0);
        let ghost task = tg[i as int];
        assert(tg_rest[0] == task);
        assert(task.post(o4));
        proof {
            assert forall|j: int| 0 <= j < outs@.len() implies #[trigger] tg_rest.drop_first()[j].post(outs@[j]) by {
                assert(outs@[j] == outs0[j + 1]);
                assert(tg_rest.drop_first()[j] == tg_rest[j + 1]);
            }
            tg_rest = tg_rest.drop_first();
            assert(tg_rest =~= tg.subrange(i + 1, nt as int));
            if i > 0 { assert(rg@[4 * i].0 == rg@[4 * i - 1].1); }
            assert(rg@[4 * i + 1].0 == rg@[4 * i].1);
            assert(rg@[4 * i + 2].0 == rg@[4 * i + 1].1);
            assert(rg@[4 * i + 3].0 == rg@[4 * i + 2].1);
        }
        let PsOut4 { o0, o1, o2, o3 } = o4;
        let r0 = rg[4 * i];
        let r1 = rg[4 * i + 1];
        let r2 = rg[4 * i + 2];
        let r3 = rg[4 * i + 3];
        append_lane(c, &set, &flags, &smap, r0.0, r0.1, o0, &mut h, &mut rr, &mut ro, Ghost(g), Ghost(task.l0));
        append_lane(c, &set, &flags, &smap, r1.0, r1.1, o1, &mut h, &mut rr, &mut ro, Ghost(g), Ghost(task.l1));
        append_lane(c, &set, &flags, &smap, r2.0, r2.1, o2, &mut h, &mut rr, &mut ro, Ghost(g), Ghost(task.l2));
        append_lane(c, &set, &flags, &smap, r3.0, r3.1, o3, &mut h, &mut rr, &mut ro, Ghost(g), Ghost(task.l3));
        i = i + 1;
    }
    Ok(h)
}

} // verus!
