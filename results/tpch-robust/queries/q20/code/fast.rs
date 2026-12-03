//! The fast path from the matching part keys to the qualifying supplier keys (`fast_supp`): the key bitmaps
//! (`keys`), one parallel scan of partsupp and lineitem against them whose outputs are split into part-key buckets
//! (`scan`, `bucket`), the decisions of the matching partsupp rows per bucket (`decide`), and the set of their
//! supplier keys (`supp`). Nothing here depends on the keys' values or the tables' order. It returns `None` only
//! when a size does not fit an index type (more than 2^31 slots in a bucket); the query then takes the general path.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::cols::*;
use crate::agent::keys::*;
use crate::agent::pspass::*;
use crate::agent::scan::*;
use crate::agent::decide::*;
use crate::agent::common::buckets::{bucket_mult, bucket_of, bnb, bk, lemma_bk_bound};
use crate::agent::normal::*;
use crate::agent::out::nations_ok;
use crate::agent::params::nat_of;
use crate::agent::supp::*;
use crate::agent::named::{Named, named_ok, lemma_named_keys, lemma_nkeys_fsup, dense_named, named_list, named_count, nkeys};
use crate::agent::den_li::sizes_ok;
use crate::agent::hpar::build_hashed_par;

verus! {

/// Buckets of a serial call: small enough buckets that a bucket's slots stay in a core's cache.
pub const NB_SERIAL: usize = 64;

/// The keys of the supplier rows whose nation key is the key of a nation row named `$3` (`fsup`): through the set
/// of those nation keys, so the cost is one set test per supplier row whatever the nation table holds.
pub fn fsup_keys(c: &Cols, ma: &Vec<usize>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Option<Vec<i64>>)
    requires cols_ok(*c, sv), nations_ok(ma@, sv, ps),
    ensures r matches Some(f) ==> fkeys_decide(ints(f@), sv, ps),
{
    // the nation keys named $3
    let mut nkeys: Vec<i64> = Vec::new();
    let mut i: usize = 0;
    while i < ma.len()
        invariant
            cols_ok(*c, sv), nations_ok(ma@, sv, ps), i <= ma@.len(),
            forall|k: int| #[trigger] ints(nkeys@).contains(k) == exists|i2: int| 0 <= i2 < i && nk(sv)[#[trigger] ma@[i2] as int] as int == k,
        decreases ma@.len() - i,
    {
        let a = ma[i];
        let ghost n0 = nkeys@;
        nkeys.push(c.nkey[a]);
        proof {
            assert forall|k: int| #[trigger] ints(nkeys@).contains(k) == exists|i2: int| 0 <= i2 < i + 1 && nk(sv)[#[trigger] ma@[i2] as int] as int == k by {
                lemma_ints_push(n0, c.nkey@[a as int], k);
                if exists|i2: int| 0 <= i2 < i + 1 && nk(sv)[#[trigger] ma@[i2] as int] as int == k {
                    let i2 = choose|i2: int| 0 <= i2 < i + 1 && nk(sv)[#[trigger] ma@[i2] as int] as int == k;
                    if i2 < i {} else {}
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|k: int| #[trigger] ints(nkeys@).contains(k) == nat_key(sv, ps, k) by {
            if ints(nkeys@).contains(k) {
                let i2 = choose|i2: int| 0 <= i2 < ma@.len() && nk(sv)[#[trigger] ma@[i2] as int] as int == k;
                assert(ma@[i2] < n_n(sv) && nname(sv, ma@[i2] as int) == nat_of(ps));
            }
            if nat_key(sv, ps, k) {
                let a = choose|a: int| 0 <= a < n_n(sv) && #[trigger] nk(sv)[a] as int == k && nname(sv, a) == nat_of(ps);
                let i2 = choose|i2: int| 0 <= i2 < ma@.len() && #[trigger] ma@[i2] == a;
                assert(nk(sv)[ma@[i2] as int] as int == k);
            }
        }
    }
    let nn = c.nn as u64;
    let dlim: u64 = if nn <= 0x0100_0000_0000 { 64 * nn + 0x1_0000 } else { 0x1_0000_0000 };
    let nkb = match build_keybits(&nkeys, dlim) { Some(k) => k, None => { return None; } };
    // the supplier keys of those nations
    let ns = c.ns;
    let mut f: Vec<i64> = Vec::new();
    let mut r: usize = 0;
    while r < ns
        invariant
            cols_ok(*c, sv), ns == c.ns, r <= ns, kb_ok(nkb, ints(nkeys@)),
            forall|k: int| #[trigger] ints(nkeys@).contains(k) == nat_key(sv, ps, k),
            forall|v: int| #[trigger] ints(f@).contains(v) == exists|r2: int| 0 <= r2 < r && #[trigger] sk(sv)[r2] as int == v
                && nat_key(sv, ps, snk(sv)[r2] as int),
        decreases ns - r,
    {
        let hit = kb_has(&nkb, c.snk[r], Ghost(ints(nkeys@)));
        let ghost f0 = f@;
        if hit {
            f.push(c.skey[r]);
        }
        proof {
            assert forall|v: int| #[trigger] ints(f@).contains(v) == exists|r2: int| 0 <= r2 < r + 1 && #[trigger] sk(sv)[r2] as int == v
                && nat_key(sv, ps, snk(sv)[r2] as int) by {
                if hit { lemma_ints_push(f0, c.skey@[r as int], v); } else { assert(f@ == f0); }
                if exists|r2: int| 0 <= r2 < r + 1 && #[trigger] sk(sv)[r2] as int == v && nat_key(sv, ps, snk(sv)[r2] as int) {
                    let r2 = choose|r2: int| 0 <= r2 < r + 1 && #[trigger] sk(sv)[r2] as int == v && nat_key(sv, ps, snk(sv)[r2] as int);
                    if r2 < r {} else {}
                }
            }
        }
        r = r + 1;
    }
    Some(f)
}

/// The scan's task count: one in a serial call; else about one task per 2^18 lineitem rows, at least one and at most
/// eight per worker, so that the threads take tasks as they finish (uneven rows, a slower memory node) and balance;
/// a task's fixed cost (its buffers, its bucket regions) stays small against its rows.
fn scan_tasks(nl: usize, workers: usize) -> (nt: usize)
    requires 1 <= workers <= MAX_WORKERS,
    ensures 1 <= nt <= 8 * MAX_WORKERS,
{
    if workers <= 1 {
        return 1;
    }
    let a = nl / 262144;
    let most = 8 * workers;
    if a > most { most } else if a < workers { workers } else { a }
}

/// Candidate multipliers of the part-key buckets (`bucket_mult` sets their low byte).
fn mul_cand(a: usize) -> u64 {
    if a == 0 { 0x9E37_79B9_7F4A_7C15 } else if a == 1 { 0xD6E8_FEB8_6659_FD93 } else { 0xD1B5_4A32_D192_ED03 }
}

/// The bucket parameter of `nb` buckets: the first of three candidate multipliers under which a sample of up to 4096
/// evenly spaced keys of `src` fills no bucket beyond twice its share plus 16, else the candidate whose fullest
/// bucket is the smallest. A sample, not a fact: a bad spread costs balance only, never a wrong answer.
fn pick_buckets(src: &[i64], nb: usize) -> (bm: u64)
    requires 1 <= nb <= 64,
    ensures bnb(bm) == nb as u64, forall|v: i64| #[trigger] bk(v, bm) < nb && 0 <= bk(v, bm),
{
    let n = src.len();
    let ns: usize = if n < 4096 { n } else { 4096 };
    let step: usize = if ns == 0 { 1 } else { n / ns };
    proof {
        if ns > 0 {
            assert(step >= 1) by (nonlinear_arith) requires step == n / ns, 1 <= ns <= n;
            assert(step * ns <= n) by (nonlinear_arith) requires step == n / ns, 1 <= ns;
        }
    }
    let lim = 2 * (ns / nb) + 16;
    let mut best = bucket_mult(nb, mul_cand(0));
    let mut best_max: usize = usize::MAX;
    let mut a: usize = 0;
    while a < 3
        invariant
            a <= 3, 1 <= nb <= 64, n == src@.len(), ns <= 4096, ns <= n, step >= 1, ns > 0 ==> step * ns <= n,
            bnb(best) == nb as u64,
        decreases 3 - a,
    {
        let bm = bucket_mult(nb, mul_cand(a));
        let mut cnt: Vec<usize> = vec![0usize; nb];
        let mut mx: usize = 0;
        let mut t: usize = 0;
        while t < ns
            invariant
                1 <= nb <= 64, n == src@.len(), ns <= 4096, ns <= n, step >= 1, ns > 0 ==> step * ns <= n, t <= ns,
                bnb(bm) == nb as u64, cnt@.len() == nb, mx <= t, forall|u: int| 0 <= u < nb ==> #[trigger] cnt@[u] <= t,
            decreases ns - t,
        {
            proof {
                assert(t * step < n) by (nonlinear_arith) requires t < ns, step * ns <= n, step >= 1;
            }
            let u = bucket_of(src[t * step], bm);
            let c = cnt[u] + 1;
            cnt.set(u, c);
            if c > mx {
                mx = c;
            }
            t = t + 1;
        }
        if mx <= lim {
            return bm;
        }
        if mx < best_max {
            best = bm;
            best_max = mx;
        }
        a = a + 1;
    }
    proof {
        assert forall|v: i64| #[trigger] bk(v, best) < nb && 0 <= bk(v, best) by { lemma_bk_bound(v, best); }
    }
    best
}

/// The lead key of the lineitem scan: whether the supplier key's coarse test passes fewer of 4096 evenly spaced
/// lineitem rows than the part key's (a hashed part-key set counts double: its exact test costs cache misses). A
/// sample, not a fact: a wrong choice costs one more coarse probe per row in the window, never a wrong answer.
fn pick_flead(c: &Cols, kb: &KeyBits, fkb: &KeyBits, Ghost(sv): Ghost<StoresView>) -> bool
    requires cols_ok(*c, sv), kb_wf(*kb), kb_wf(*fkb),
{
    let nl = c.nl;
    if nl == 0 {
        return false;
    }
    let ns: usize = if nl < 4096 { nl } else { 4096 };
    let step = nl / ns;
    proof {
        assert(step >= 1) by (nonlinear_arith) requires step == nl / ns, 1 <= ns <= nl;
        assert(step * ns <= nl) by (nonlinear_arith) requires step == nl / ns, 1 <= ns;
    }
    let mut kc: u64 = 0;
    let mut fc: u64 = 0;
    let mut t: usize = 0;
    while t < ns
        invariant
            cols_ok(*c, sv), nl == c.nl, 1 <= ns <= 4096, ns <= nl, step >= 1, step * ns <= nl, t <= ns, kc <= t, fc <= t,
            kb_wf(*kb), kb_wf(*fkb),
        decreases ns - t,
    {
        proof {
            assert(t * step < nl) by (nonlinear_arith) requires t < ns, step * ns <= nl, step >= 1;
        }
        let r = t * step;
        if kb_coarse(kb, c.lpk[r]) {
            kc = kc + 1;
        }
        if kb_coarse(fkb, c.lsk[r]) {
            fc = fc + 1;
        }
        t = t + 1;
    }
    let kw = if kb.dense { kc } else { 2 * kc };
    fc < kw
}

/// The fewest keys whose hashed set is built by parallel tasks (fewer: a serial build of a few milliseconds at most).
pub const PAR_HASH_MIN: usize = 0x1_0000;

/// Whether the span of `l`'s values needs at most `dlim` bits (a bitmap, not a hashed set, would hold them).
fn dense_span(l: &Vec<i64>, dlim: u64) -> bool {
    let n = l.len();
    if n == 0 {
        return true;
    }
    let mut kmin: i64 = l[0];
    let mut kmax: i64 = l[0];
    let mut x: usize = 1;
    while x < n
        invariant n == l@.len(), 1 <= x <= n, kmin <= kmax,
        decreases n - x,
    {
        let v = l[x];
        if v < kmin { kmin = v; }
        if v > kmax { kmax = v; }
        x = x + 1;
    }
    let span_i: i128 = (kmax as i128) - (kmin as i128) + 1;
    span_i <= dlim as i128 && span_i <= 0xFFFF_FF00
}

/// The qualifying supplier keys by the fast path; `Ok(None)` only when a size does not fit an index type.
/// `keys` are the matching part keys `ks`, or (`kall`) every part key of lineitem and partsupp is one of `ks` and
/// `keys` is not read.
pub fn fast_supp(c: &Cols, keys: &Vec<i64>, kb0: Option<KeyBits>, npk: usize, psample: &Vec<i64>, kall: bool, Ghost(ks): Ghost<Seq<int>>, ma: &Vec<usize>, fro: &Option<Named>, dlo: i32, dhi: i32, workers: usize,
    dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<Option<SuppSet>, WorkerFailure>)
    requires
        cols_ok(*c, sv), model_ok(sv), sizes_ok(sv), 1 <= workers <= MAX_WORKERS,
        keys_decide(ks, sv, ps), nations_ok(ma@, sv, ps), fro matches Some(nm) ==> named_ok(*nm, sv, ps),
        !kall && kb0 is None ==> ints(keys@) == ks,
        kb0 matches Some(k) ==> kb_ok(k, ks),
        kall ==> kall_ok(ks, sv) && kb0 is None, crate::agent::tables::fk_li_ps(sv),
    ensures r matches Ok(Some(ss)) ==> supp_ok(ss, sv, ps, dlo as int, dhi as int),
{
    // the output buffers hold three values per row
    if c.nl > usize::MAX / 4 || c.nps > usize::MAX / 4 {
        return Ok(None);
    }
    // the keys of the suppliers that can reach the output (`fks`), as a set: from the named pieces when their keys
    // are dense (no join), else from one list (the pieces joined, or the keys found from the nation keys)
    let ns = c.ns as u64;
    let fdlim: u64 = if ns <= 0x0100_0000_0000 { 64 * ns + 0x1_0000 } else { 0x1_0000_0000 };
    let mut flist: Vec<i64> = Vec::new();
    let mut fkb_d: Option<KeyBits> = None;
    let ghost mut fks: Seq<int> = Seq::empty();
    match fro {
        Some(nm) => {
            proof { lemma_nkeys_fsup(*nm, sv, ps); }
            match dense_named(nm, fdlim, Ghost(sv), Ghost(ps)) {
                Some(k) => {
                    fkb_d = Some(k);
                    proof { fks = ints(nkeys(*nm)); }
                },
                None => {
                    let jl = named_list(nm, Ghost(sv), Ghost(ps));
                    proof { lemma_named_keys(jl, sv, ps); }
                    flist = jl.keys;
                    proof { fks = ints(flist@); }
                },
            }
        },
        None => match fsup_keys(c, ma, Ghost(sv), Ghost(ps)) {
            Some(f) => {
                flist = f;
                proof { fks = ints(flist@); }
            },
            None => { return Ok(None); },
        },
    }
    proof { assert(fkeys_decide(fks, sv, ps)); }
    // none: no supplier qualifies there
    if fkb_d.is_none() && flist.len() == 0 {
        let ss = set_of(Vec::new(), 0);
        proof {
            assert forall|v: int| #[trigger] fsup(sv, ps, v) implies (ints(ss.keys@).contains(v) == in_supp(sv, ps, dlo as int, dhi as int, v)) by {
                assert(!fks.contains(v));
            }
        }
        return Ok(Some(ss));
    }
    let nf = match fro {
        Some(nm) => if fkb_d.is_some() { named_count(nm) } else { flist.len() },
        None => flist.len(),
    };
    let fkb = match fkb_d {
        Some(k) => k,
        None => match build_keybits(&flist, fdlim) { Some(k) => k, None => { return Ok(None); } },
    };
    // the key set: built by the part pass (a bitmap from its tasks' lists), else a bitmap when the keys' span needs at
    // most 64 bits per part row, else hashed
    let listed = kb0.is_none();
    let kb = match kb0 {
        Some(k) => k,
        None => {
            let dlim: u64 = if c.np as u64 <= 0x0100_0000_0000 { 64 * (c.np as u64) + 0x1_0000 } else { 0x1_0000_0000 };
            // many sparse keys: the hashed set by parallel tasks (else, or when their keys collide, serially)
            let kp = if workers > 1 && keys.len() >= PAR_HASH_MIN && !dense_span(keys, dlim) { build_hashed_par(keys, dispatch) } else { None };
            match kp {
                Some(kb) => kb,
                None => match build_keybits(keys, dlim) {
                    Some(kb) => kb,
                    None => { return Ok(None); },
                },
            }
        },
    };
    // one bucket per worker (a serial call: NB_SERIAL buckets, decided one after another); the multiplier from a
    // sample of the matching keys (of the part pass's lists when there is no joined list)
    let nb = if workers == 1 { NB_SERIAL } else { workers };
    let bm = pick_buckets(if kall { c.pkey } else if listed { keys.as_slice() } else { psample.as_slice() }, nb);
    // the lead key of the lineitem scan (a match-all pattern: the supplier key, the part key is not tested)
    let flead = kall || pick_flead(c, &kb, &fkb, Ghost(sv));
    let nt = scan_tasks(c.nl, workers);
    let fkb_a = Arc::new(fkb);
    // the narrow key set can only be small when a part's suppliers rarely include one of `fks`: matching partsupp
    // rows with such a supplier number about (partsupp rows per part) x (share of such suppliers) per matching part
    // (a bound, not a sample); otherwise partsupp and lineitem are scanned in one parallel pass
    let (a1, a2, b1, b2) = (c.nps as u128, nf as u128, c.np as u128, c.ns as u128);
    proof {
        assert(a1 * a2 <= 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFFu128) by (nonlinear_arith)
            requires a1 <= 0xFFFF_FFFF_FFFF_FFFFu128, a2 <= 0xFFFF_FFFF_FFFF_FFFFu128;
        assert(b1 * b2 <= 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFFu128) by (nonlinear_arith)
            requires b1 <= 0xFFFF_FFFF_FFFF_FFFFu128, b2 <= 0xFFFF_FFFF_FFFF_FFFFu128;
    }
    let narrow = a1 * a2 <= (b1 * b2) / 4;
    let outs = if kall || !narrow {
        match scan_pass(c, Arc::new(kb), kall, flead, fkb_a.clone(), dlo, dhi, nt, nb, bm, dispatch, Ghost(sv), Ghost(ps), Ghost(ks), Ghost(fks)) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        }
    } else {
        // partsupp first: the part keys of its matching rows whose supplier can reach the output are the only part
        // keys a recorded lineitem row can have (lineitem -> partsupp); when they are few against the matching keys,
        // the lineitem half tests them instead
        let kb_a = Arc::new(kb);
        let pso = match ps_phase(c, kb_a.clone(), kall, fkb_a.clone(), nt, nb, bm, dispatch, Ghost(sv), Ghost(ps), Ghost(ks), Ghost(fks)) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        };
        let mut k2: Option<KeyBits> = None;
        let ghost mut k2s: Seq<int> = ks;
        proof {
            assert forall|t: int| 0 <= t < nt && (#[trigger] pso@[t]).kept implies
                kl_ok(pso@[t].kl@, sv, ps, ps_lo(sv, nt as int, t), ps_lo(sv, nt as int, t + 1)) by {
                assert(pso_ok(pso@[t], sv, ps, nb as int, bm, ps_lo(sv, nt as int, t), ps_lo(sv, nt as int, t + 1)));
            }
        }
        match narrow_keys(&pso, nt, Ghost(sv), Ghost(ps), Ghost(ks)) {
            Some(l) => {
                if l.len() <= npk / 4 {
                    let dlim: u64 = if c.np as u64 <= 0x0100_0000_0000 { 64 * (c.np as u64) + 0x1_0000 } else { 0x1_0000_0000 };
                    if dense_span(&l, dlim) {
                        let kk = build_keybits(&l, dlim);
                        if kk.is_some() {
                            proof {
                                k2s = ints(l@);
                                lemma_narrow_eq(k2s, ks, sv, ps);
                            }
                        }
                        k2 = kk;
                    }
                }
            },
            None => {},
        }
        proof {
            if k2s == ks {
                assert forall|l: int| 0 <= l < n_l(sv) && fsup(sv, ps, crate::agent::tables::lsk(sv)[l] as int) implies
                    (k2s.contains(#[trigger] crate::agent::tables::lpk(sv)[l] as int) == ks.contains(crate::agent::tables::lpk(sv)[l] as int)) by {}
            }
            assert(narrow_eq(k2s, ks, sv, ps));
        }
        let lio = match k2 {
            Some(k) => {
                let fl = pick_flead(c, &k, &*fkb_a, Ghost(sv));
                match line_phase(c, Arc::new(k), false, fl, fkb_a.clone(), dlo, dhi, nt, nb, bm, dispatch, Ghost(sv), Ghost(ps), Ghost(k2s), Ghost(fks)) {
                    Ok(o) => o,
                    Err(e) => { return Err(e); },
                }
            },
            None => match line_phase(c, kb_a, kall, flead, fkb_a.clone(), dlo, dhi, nt, nb, bm, dispatch, Ghost(sv), Ghost(ps), Ghost(k2s), Ghost(fks)) {
                Ok(o) => o,
                Err(e) => { return Err(e); },
            },
        };
        zip_outs(pso, lio, nt, Ghost(sv), Ghost(ps), Ghost(ks), Ghost(k2s), Ghost(dlo as int), Ghost(dhi as int), Ghost(nb as int), Ghost(bm))
    };
    let res = match decide_pass(outs, workers, nt, nb, bm, dispatch, Ghost(sv), Ghost(ps), Ghost(ks), Ghost(dlo as int), Ghost(dhi as int)) {
        Ok(Some(r)) => r,
        Ok(None) => { return Ok(None); },
        Err(e) => { return Err(e); },
    };
    let ss = supp_from_decisions(&res, nb, bm, nf, &*fkb_a, Ghost(fks), Ghost(sv), Ghost(ps), Ghost(dlo as int), Ghost(dhi as int));
    Ok(Some(ss))
}

} // verus!
