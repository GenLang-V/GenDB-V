//! The passes of a call: the setup (`build_dir`: the part pass, the key indexes, the customer and supplier bits, the
//! orders side `order_plan`), then the lineitem pass: `line_pass` (each task scans `PER_TASK` chunks spread over the
//! table; one worker scans on the calling thread, in blocks of `SBLK` rows) or `cand_pass` (the rows listed by the
//! semi-join pass, in slices of equal counts); the tasks' totals are merged. Each task allocates its block buffers
//! and its output itself.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::line::*;
use crate::agent::cols::*;
use crate::agent::lookup::*;
use crate::agent::partpass::*;
use crate::agent::acc::*;
use crate::agent::stages::*;
use crate::agent::cset::*;
use crate::agent::ofirst::*;
use crate::agent::semi::*;
use crate::agent::common::keyindex::*;
use crate::agent::common::bits::word_bit;

verus! {

/// Rows per task below which a pass over a table uses fewer tasks (starting a task outweighs the work; set on the
/// earlier runtime, which started one thread per task).
pub const MIN_TASK_ROWS: usize = 65536;

/// Tasks for a pass over `n` rows: one per `MIN_TASK_ROWS` rows, at most `workers`.
pub fn tasks_for(n: usize, workers: usize) -> (t: usize)
    requires 1 <= workers <= MAX_WORKERS,
    ensures 1 <= t <= workers,
{
    let t = n / MIN_TASK_ROWS;
    if t < 1 { 1 } else if t > workers { workers } else { t }
}

/// The key index of a column over every row: `LINEAR` or `SORTED` when the layout pass finds it, else `HASH`.
pub fn index_all(keys: &'static [i64], n: usize, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<Arc<KeyIndex>, WorkerFailure>)
    requires keys@.len() == n, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(ix) ==> all_sel(*ix, keys@, n as nat),
{
    let nt = tasks_for(n, workers);
    let lay = match layout(keys, n, nt, dispatch) {
        Ok(l) => l,
        Err(e) => { return Err(e); },
    };
    let sel = all_rows(n);
    proof {
        assert forall|r: int| 0 <= r < n implies #[trigger] word_bit(ones(n as nat), r) by { lemma_ones(n as nat, r); }
        assert(sel@.len() * 64 >= n) by (nonlinear_arith) requires sel@.len() == (n + 63) / 64;
    }
    match ordered_index(keys, n, lay, true) {
        Some(ix) => Ok(Arc::new(ix)),
        None => hash_index(keys, n, sel, nt, dispatch),
    }
}

/// An estimate of the lineitem rows whose part matches: the exact part test on `samples` evenly spaced rows,
/// scaled to all rows (a hint for choosing a plan; proves nothing).
fn sampled_hits(c: &Cols, pbits: &Vec<u64>, pix: &KeyIndex, samples: usize) -> (r: usize)
    requires index_ok(*pix), (*pix).keys@ == c.p_key@, (*pix).n == c.np, 64 * pbits@.len() >= c.np, c.l_pk@.len() == c.nl,
{
    if c.nl == 0 || samples == 0 {
        return 0;
    }
    let stride = if c.nl / samples > 1 { c.nl / samples } else { 1 };
    let mut hits: usize = 0;
    let mut seen: usize = 0;
    let mut r: usize = 0;
    while r < c.nl
        invariant c.l_pk@.len() == c.nl, index_ok(*pix), (*pix).n == c.np, 64 * pbits@.len() >= c.np, stride >= 1,
            hits <= seen,
        decreases c.nl - r,
    {
        match lookup(pix, c.l_pk[r]) {
            Some(p) => {
                proof { assert((p as int) / 64 < pbits@.len()); }
                if (pbits[p / 64] >> ((p % 64) as u64)) & 1 == 1 && hits < usize::MAX {
                    hits = hits + 1;
                }
            },
            None => {},
        }
        if seen < usize::MAX { seen = seen + 1; }
        if hits > seen { hits = seen; }
        r = if c.nl - r > stride { r + stride } else { c.nl };
    }
    // hits / seen of all rows
    if seen == 0 {
        return 0;
    }
    proof {
        assert((hits as u128) * (c.nl as u128) <= 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128) by (nonlinear_arith)
            requires hits <= 0xffff_ffff_ffff_ffffu128, c.nl <= 0xffff_ffff_ffff_ffffu128;
    }
    let scaled = (hits as u128) * (c.nl as u128) / (seen as u128);
    if scaled > usize::MAX as u128 { usize::MAX } else { scaled as usize }
}

/// A copy of a bitmap.
fn copy_words(v: &Vec<u64>) -> (w: Vec<u64>)
    ensures w@ == v@,
{
    let mut w: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), w@ == v@.subrange(0, i as int),
        decreases v@.len() - i,
    {
        w.push(v[i]);
        i = i + 1;
    }
    proof { assert(w@ =~= v@); }
    w
}

/// A copy of a flag vector.
fn copy_flags(v: &Vec<bool>) -> (w: Vec<bool>)
    ensures w@ == v@,
{
    let mut w: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), w@ == v@.subrange(0, i as int),
        decreases v@.len() - i,
    {
        w.push(v[i]);
        i = i + 1;
    }
    proof { assert(w@ =~= v@); }
    w
}

/// The key bitmap of the part rows of type `$3` over the range of the part keys (the first and last key when they
/// look sorted, else their minimum and maximum), when that range is at most `DENSE_BITS` bits per part row.
fn try_pdense(c: &Cols, pbits: &Vec<u64>, sorted: bool, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Option<(i64, usize, Vec<u64>)>)
    requires cols_ok(*c, sv), pbits_ok(pbits@, sv, typ_of(ps)),
    ensures
        r matches Some(t) ==> 64 * t.2@.len() >= t.1
            && (forall|x: int| 0 <= x < t.1 ==> #[trigger] word_bit(t.2@, x) == key_sel(p_key(sv), pbits@, n_p(sv) as int, t.0 + x))
            && (forall|q: int| 0 <= q < n_p(sv) && #[trigger] word_bit(pbits@, q) ==> t.0 <= p_key(sv)[q] < t.0 + t.1),
{
    let n = c.np;
    if n == 0 {
        return None;
    }
    let mut lo = c.p_key[0];
    let mut hi = c.p_key[n - 1];
    if !sorted {
        hi = lo;
        let mut i: usize = 1;
        while i < n
            invariant c.p_key@.len() == n, 1 <= i <= n,
            decreases n - i,
        {
            let k = c.p_key[i];
            if k < lo { lo = k; }
            if k > hi { hi = k; }
            i = i + 1;
        }
    }
    let width = (hi as i128) - (lo as i128) + 1;
    if !(width > 0 && (width as u128) <= (n as u128) * (DENSE_BITS as u128) && width <= usize::MAX as i128) {
        return None;
    }
    let span = width as usize;
    match dense_bits(c.p_key, n, pbits, lo, span) {
        Some(b) => Some((lo, span, b)),
        None => None,
    }
}

/// The `RANGE` index of the order keys when they are nearly in order: built in one pass, kept when the lookups of
/// 256 evenly spaced lineitem order keys scan at most 4 segments on average (a hint; the index is checked either
/// way), with the sampled count of lineitem rows whose order is selected.
fn near_index(c: &Cols, cs: &CSet, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<(Option<Arc<KeyIndex>>, usize), WorkerFailure>)
    requires cols_ok(*c, sv), keys_ok(sv), 1 <= workers <= MAX_WORKERS, cset_ok(*cs, sv, ps),
    ensures r matches Ok((Some(ix), _)) ==> index_ok(*ix) && (*ix).keys@ == o_key(sv) && (*ix).n == n_o(sv)
        && (*ix).mode == RANGE && forall|x: int| 0 <= x < n_o(sv) ==> #[trigger] word_bit((*ix).sel@, x),
{
    let rix = match range_index(c.o_key, c.no, workers, dispatch) {
        Ok(ix) => ix,
        Err(e) => { return Err(e); },
    };
    let samples: usize = 256;
    let stride = if c.nl / samples > 1 { c.nl / samples } else { 1 };
    let mut span: usize = 0;
    let mut seen: usize = 0;
    let mut r: usize = 0;
    while r < c.nl
        invariant cols_ok(*c, sv), index_ok(rix), rix.mode == RANGE, stride >= 1,
        decreases c.nl - r,
    {
        let w = range_span(&rix, c.l_ok[r]);
        span = if usize::MAX - span > w { span + w } else { usize::MAX };
        if seen < usize::MAX { seen = seen + 1; }
        r = if c.nl - r > stride { r + stride } else { c.nl };
    }
    if span / 4 > seen {
        return Ok((None, 0));
    }
    proof {
        assert forall|x: int| 0 <= x < n_o(sv) implies #[trigger] word_bit(rix.sel@, x) by { lemma_ones(c.no as nat, x); }
    }
    let rix = Arc::new(rix);
    let (ho, _) = sampled_ord_hits(c, &*rix, cs, 1024, Ghost(sv), Ghost(ps));
    Ok((Some(rix), ho))
}

/// The orders side of the plan: the order key index, the orders coarse filter (`ofilt`), whether the scan goes order
/// first, and the estimated number of exact part tests of the scan.
pub struct OPlan {
    pub oix: Arc<KeyIndex>,
    pub ocoarse: Box<[u64; CW]>,
    pub ofilt: bool,
    pub obits: Vec<u64>,
    pub osel: bool,
    pub ofirst: bool,
    pub tests: usize,
    pub kf: Arc<Box<[u64; CW]>>,
    pub kfon: bool,
}

pub open spec fn oplan_ok(o: OPlan, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& index_ok(*o.oix) && (*o.oix).keys@ == o_key(sv) && (*o.oix).n == n_o(sv)
    &&& (*o.oix).mode != GUESS ==> forall|r: int| 0 <= r < n_o(sv) && #[trigger] dsel(sv, ps, (**o.kf)@, o.kfon, r) ==> word_bit((*o.oix).sel@, r)
    &&& o.osel ==> 64 * o.obits@.len() >= n_o(sv)
        && forall|r: int| 0 <= r < n_o(sv) ==> #[trigger] word_bit(o.obits@, r) == dsel(sv, ps, (**o.kf)@, o.kfon, r)
    &&& (*o.ocoarse)@.len() == CW
    &&& o.ofilt ==> forall|r: int| 0 <= r < n_o(sv) && #[trigger] dsel(sv, ps, (**o.kf)@, o.kfon, r) ==> word_bit((*o.ocoarse)@, khash(o_key(sv)[r]))
    &&& o.kfon ==> kf_cov((**o.kf)@, sv, ps, 0, n_l(sv) as int)
}

/// The semi-join filter that passes every key.
fn kf_off() -> (f: Arc<Box<[u64; CW]>>)
{
    Arc::new(Box::new([0u64; CW]))
}

/// The orders side: when a sample of the order keys looks sorted, an index in key order (the unchecked `GUESS`
/// layout, whose miss makes the caller rebuild without it, or the checked LINEAR / SORTED one), used order first
/// when fewer sampled lineitems pass the order test than the part test (`hp` rows) and the lineitems look clustered
/// by order, else part first when the part candidates are few against the orders; otherwise HASH over the orders
/// dated inside the window whose customer is in region `$2` (filtering the orders first pays whatever their order),
/// with their coarse filter.
/// On the HASH side, when few lineitem rows match the part type against the orders, the orders whose key misses the
/// semi-join filter of those rows (`semi`) are left out of the selection, its customer tests and its index.
/// The customer set comes back with the key bitmap when the chosen scan tests many orders' customers.
fn order_plan(c: &Cols, cs: Arc<CSet>, cin: Vec<u64>, hp: usize, pb: &Vec<u64>, pix: Arc<KeyIndex>, workers: usize,
    allow_guess: bool, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<(OPlan, Arc<CSet>, Option<Vec<Vec<usize>>>), WorkerFailure>)
    requires cols_ok(*c, sv), keys_ok(sv), 1 <= workers <= MAX_WORKERS, cset_ok(*cs, sv, ps), cin_ok(cin@, sv, ps),
        pbits_ok(pb@, sv, typ_of(ps)), index_ok(*pix), (*pix).keys@ == p_key(sv), (*pix).n == n_p(sv),
        forall|r: int| 0 <= r < n_p(sv) && #[trigger] p_type(sv, r) == typ_of(ps) ==> word_bit((*pix).sel@, r),
    ensures
        r matches Ok((o, s, _)) ==> oplan_ok(o, sv, ps) && (!allow_guess ==> (*o.oix).mode != GUESS) && cset_ok(*s, sv, ps),
        r matches Ok((_, _, Some(cl))) ==> cands_ok(cl@, sv, ps, n_l(sv) as int),
{
    let ot = tasks_for(c.no, workers);
    if looks_sorted(c.o_key, c.no, 4096) {
        let oord: Option<Arc<KeyIndex>> = if allow_guess {
            match sample_dir(c.o_key, c.no, ot, dispatch) {
                Ok(v) => Some(Arc::new(guess_index(c.o_key, c.no, v))),
                Err(e) => { return Err(e); },
            }
        } else {
            let olay = match layout(c.o_key, c.no, ot, dispatch) {
                Ok(l) => l,
                Err(e) => { return Err(e); },
            };
            match ordered_index(c.o_key, c.no, olay, true) {
                Some(ix) => {
                    proof {
                        assert forall|r: int| 0 <= r < n_o(sv) implies #[trigger] word_bit(ones(c.no as nat), r) by { lemma_ones(c.no as nat, r); }
                    }
                    Some(Arc::new(ix))
                },
                None => None,
            }
        };
        // every sampled lineitem's order exists (the foreign key): a guessed search that misses one means the orders
        // are not sorted, and a pass over the guess would abort; such keys, or a checked layout that is not sorted,
        // take the segment-range index when they are nearly in order, else the hashed side
        let (oord, ho) = match oord {
            Some(oix) => {
                let (ho, miss) = sampled_ord_hits(c, &*oix, &*cs, 4096, Ghost(sv), Ghost(ps));
                if miss && oix.mode == GUESS {
                    match near_index(c, &*cs, ot, dispatch, Ghost(sv), Ghost(ps)) {
                        Ok(x) => x,
                        Err(e) => { return Err(e); },
                    }
                } else {
                    (Some(oix), ho)
                }
            },
            None => match near_index(c, &*cs, ot, dispatch, Ghost(sv), Ghost(ps)) {
                Ok(x) => x,
                Err(e) => { return Err(e); },
            },
        };
        match oord {
            Some(oix) => {
                let ofirst = ho < hp && looks_sorted(c.l_ok, c.nl, 4096);
                if ofirst || hp <= c.no / 4 {
                    let tests = if ofirst { ho } else { hp };
                    // the key bitmap is one serial pass over the customers; part first, a sorted search per
                    // candidate costs less unless the candidates are many against the customers per worker
                    proof {
                        assert((c.nc as u128) * (workers as u128) <= 0xffff_ffff_ffff_ffffu128 * 64) by (nonlinear_arith)
                            requires c.nc <= 0xffff_ffff_ffff_ffffu128, workers <= 64;
                    }
                    let dense = ofirst || (hp as u128) * 16 > (c.nc as u128) * (workers as u128);
                    let cs2 = if dense { upgrade_cset(c, cs, cin, Ghost(sv), Ghost(ps)) } else { cs };
                    return Ok((OPlan { oix, ocoarse: Box::new([0u64; CW]), ofilt: false, obits: Vec::new(), osel: false, ofirst, tests,
                        kf: kf_off(), kfon: false }, cs2, None));
                }
            },
            None => {},
        }
    }
    let cs = upgrade_cset(c, cs, cin, Ghost(sv), Ghost(ps));
    // the semi-join filter pays one pass over `l_partkey` while the matching lineitem rows set at most about a fifth
    // of its bits and are few against the orders (each order it rejects skips its customer probe and the index)
    let semi = hp <= 0x8_0000 && hp <= c.no / 4;
    // the same pass lists each task's matching rows (room for twice its share of the estimate), so that the scan
    // visits only them
    let (kf, kfon, cl) = if semi {
        let pa = Arc::new(copy_words(pb));
        let co = Arc::new(build_coarse(pb, c.p_key, c.np));
        let lt = tasks_for(c.nl, workers);
        let cap = hp / lt * 2 + 4096;
        match kf_build(c, pa, co, pix, lt, cap, dispatch, Ghost(sv), Ghost(ps)) {
            Ok((f, cl)) => (Arc::new(f), true, cl),
            Err(e) => { return Err(e); },
        }
    } else {
        (kf_off(), false, None)
    };
    let ob = match ord_bits(c, cs.clone(), kf.clone(), kfon, ot, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(b) => b,
        Err(e) => { return Err(e); },
    };
    // the selected order keys also give a coarse filter that the scan checks before the part probe, while they fill
    // at most about a fifth of its bits (a fuller filter passes nearly everything and costs a serial pass)
    let ofilt = sel_count(&ob, c.no) <= 0x8_0000;
    let oc = if ofilt { build_coarse(&ob, c.o_key, c.no) } else { Box::new([0u64; CW]) };
    proof {
        if ofilt {
            assert forall|r: int| 0 <= r < n_o(sv) && #[trigger] dsel(sv, ps, (**kf)@, kfon, r) implies word_bit(oc@, khash(o_key(sv)[r])) by {
                assert(word_bit(ob@, r));
            }
        }
    }
    let obits = copy_bits(&ob);
    let ix = match hash_index(c.o_key, c.no, ob, ot, dispatch) {
        Ok(ix) => ix,
        Err(e) => { return Err(e); },
    };
    Ok((OPlan { oix: ix, ocoarse: oc, ofilt, obits, osel: true, ofirst: false, tests: hp, kf, kfon }, cs, cl))
}

/// The part pass, the key indexes, the customer set, the supplier flags, the orders side and the coarse filter.
pub fn build_dir(c: &Cols, pnat: &[u8], preg: &[u8], ptyp: &'static [u8], workers: usize, allow_guess: bool,
    dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<(Dir, Option<Vec<Vec<usize>>>), WorkerFailure>)
    requires
        cols_ok(*c, sv), keys_ok(sv), 1 <= workers <= MAX_WORKERS,
        pnat@ == nat_of(ps), preg@ == reg_of(ps), ptyp@ == typ_of(ps),
    ensures
        r matches Ok((d, _)) ==> dir_ok(d, sv, ps) && (!allow_guess ==> (*d.oix).mode != GUESS),
        r matches Ok((_, Some(cl))) ==> cands_ok(cl@, sv, ps, n_l(sv) as int),
{
    let plen = ptyp.len();
    let pc = PartCols { key: c.p_key, offs: c.p_toffs, bytes: c.p_tbytes, nb: c.p_tnb, pat: ptyp, plen, np: c.np };
    let (pbits, _) = match part_pass(pc, tasks_for(c.np, workers), dispatch, Ghost(sv), Ghost(typ_of(ps))) {
        Ok(x) => x,
        Err(e) => { return Err(e); },
    };
    // part keys: LINEAR or SORTED (no build), else HASH over the matching rows
    let pt = tasks_for(c.np, workers);
    let play = match layout(c.p_key, c.np, pt, dispatch) {
        Ok(l) => l,
        Err(e) => { return Err(e); },
    };
    let pix0 = match ordered_index(c.p_key, c.np, play, true) {
        Some(ix) => {
            proof {
                assert forall|r: int| 0 <= r < n_p(sv) implies #[trigger] word_bit(ones(c.np as nat), r) by { lemma_ones(c.np as nat, r); }
            }
            Arc::new(ix)
        },
        None => match hash_index(c.p_key, c.np, copy_words(&pbits), pt, dispatch) {
            Ok(ix) => ix,
            Err(e) => { return Err(e); },
        },
    };
    let six = match index_all(c.s_key, c.ns, workers, dispatch) {
        Ok(ix) => ix,
        Err(e) => { return Err(e); },
    };
    let nix = match index_all(c.n_key, c.nn, workers, dispatch) {
        Ok(ix) => ix,
        Err(e) => { return Err(e); },
    };
    let rix = match index_all(c.r_key, c.nr, workers, dispatch) {
        Ok(ix) => ix,
        Err(e) => { return Err(e); },
    };
    let flags = build_natdir(c, &*rix, pnat, preg, Ghost(sv), Ghost(ps));
    let rin = Arc::new(copy_flags(&flags.rin));
    let rthen = Arc::new(copy_flags(&flags.rthen));
    // supplier flags: its nation exists, it is named `$1`
    let st = tasks_for(c.ns, workers);
    let snat = match supp_bits(c, nix.clone(), rthen.clone(), false, st, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(b) => b,
        Err(e) => { return Err(e); },
    };
    let sthen = match supp_bits(c, nix.clone(), rthen.clone(), true, st, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(b) => b,
        Err(e) => { return Err(e); },
    };
    // customers of region `$2`: their row bits, then the set by key (LINEAR, key bitmap, or HASH)
    let ct = tasks_for(c.nc, workers);
    let cin = match cust_bits(c, nix.clone(), rin.clone(), ct, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(b) => b,
        Err(e) => { return Err(e); },
    };
    let clay = match layout(c.c_key, c.nc, ct, dispatch) {
        Ok(l) => l,
        Err(e) => { return Err(e); },
    };
    let cin2 = copy_bits(&cin);
    let cs0 = match build_cset(c, cin, clay, ct, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(s) => Arc::new(s),
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|x: int| 0 <= x < n_s(sv) implies #[trigger] word_bit(snat@, x) == supp_nat(sv, x) by {
            assert(supp_want(sv, ps, false)[x] == supp_nat(sv, x));
        }
        assert forall|x: int| 0 <= x < n_s(sv) implies #[trigger] word_bit(sthen@, x) == supp_then(sv, ps, x) by {
            assert(supp_want(sv, ps, true)[x] == supp_then(sv, ps, x));
        }
    }
    let hp = sampled_hits(c, &pbits, &*pix0, 4096);
    let (op, cs, cl) = match order_plan(c, cs0, cin2, hp, &pbits, pix0.clone(), workers, allow_guess, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    // a sorted part search costs more per test than a hash probe: worth a HASH build when the scan tests many rows
    // against the parts (on one worker the build is a single cheap pass; with more, its rounds cost more than the
    // searches they save unless the tests outnumber the parts)
    // (the candidate pass tests no part)
    let listed = match cl { Some(_) => true, None => false };
    let hash_part = !listed && if workers == 1 { op.tests >= c.np / 64 } else { op.tests / 2 >= c.np };
    // a key bitmap of the matching parts costs one serial pass and answers each test with one bit, when the part keys
    // span a compact range (in any row order)
    let pd = if pix0.mode != LINEAR && hash_part { try_pdense(c, &pbits, pix0.mode == SORTED, Ghost(sv), Ghost(ps)) } else { None };
    let (pdense, pbase, pspan, pdbits) = match pd {
        Some((b, s, v)) => (true, b, s, v),
        None => (false, 0i64, 0usize, Vec::new()),
    };
    let pix = if pix0.mode == SORTED && hash_part && !pdense {
        match hash_index(c.p_key, c.np, copy_words(&pbits), pt, dispatch) {
            Ok(ix) => ix,
            Err(e) => { return Err(e); },
        }
    } else {
        pix0
    };
    // the coarse filter only serves the part-first scan
    let coarse = if op.ofirst { full_coarse(&pbits, c.p_key, c.np) } else { build_coarse(&pbits, c.p_key, c.np) };
    let d = Dir { pbits, coarse, pdense, pbase, pspan, pdbits, ocoarse: op.ocoarse, ofilt: op.ofilt, obits: op.obits, kf: op.kf, kfon: op.kfon, osel: op.osel,
        ofirst: op.ofirst, pix, oix: op.oix, cs, six, snat, sthen };
    proof {
        assert(pbits_ok(d.pbits@, sv, typ_of(ps)));
        assert(coarse_ok((*d.coarse)@, d.pbits@, p_key(sv), n_p(sv) as int));
        assert(index_ok(*d.pix) && (*d.pix).keys@ == p_key(sv) && (*d.pix).n == n_p(sv));
        assert(forall|r: int| 0 <= r < n_p(sv) && #[trigger] p_type(sv, r) == typ_of(ps) ==> word_bit((*d.pix).sel@, r));
        assert(index_ok(*d.oix) && (*d.oix).keys@ == o_key(sv) && (*d.oix).n == n_o(sv));
        assert((*d.oix).mode != GUESS ==> forall|r: int| 0 <= r < n_o(sv) && #[trigger] dsel(sv, ps, (**d.kf)@, d.kfon, r) ==> word_bit((*d.oix).sel@, r));
        assert(cset_ok(*d.cs, sv, ps));
        assert((*d.ocoarse)@.len() == CW);
        assert(d.ofilt ==> forall|r: int| 0 <= r < n_o(sv) && #[trigger] dsel(sv, ps, (**d.kf)@, d.kfon, r) ==> word_bit((*d.ocoarse)@, khash(o_key(sv)[r])));
        assert(all_sel(*d.six, s_key(sv), n_s(sv)));
    }
    Ok((d, cl))
}

/// Chunks per task of the lineitem pass: task `t` of `nt` scans the chunks `t, t + nt, t + 2 nt, ..`, so work that
/// gathers in one stretch of rows spreads over all tasks.
pub const PER_TASK: usize = 32;

/// First row of chunk `k` of `ch` rows, capped at `n`.
pub open spec fn chunk_at(k: int, ch: int, n: int) -> int { if k * ch >= n { n } else { k * ch } }

fn chunk_exec(k: usize, ch: usize, n: usize) -> (r: usize)
    ensures r as int == chunk_at(k as int, ch as int, n as int),
    no_unwind
{
    proof {
        assert((k as u128) * (ch as u128) <= 0xffff_ffff_ffff_ffffu128 * 0xffff_ffff_ffff_ffffu128) by (nonlinear_arith)
            requires k <= 0xffff_ffff_ffff_ffffu64, ch <= 0xffff_ffff_ffff_ffffu64;
    }
    let v = (k as u128) * (ch as u128);
    if v >= n as u128 { n } else { v as usize }
}

proof fn lemma_chunk_mono(k: int, ch: int, n: int)
    requires 0 <= k, 0 <= ch, 0 <= n,
    ensures chunk_at(k, ch, n) <= chunk_at(k + 1, ch, n), 0 <= chunk_at(k, ch, n) <= n,
{
    assert(k * ch <= (k + 1) * ch) by (nonlinear_arith) requires 0 <= k, 0 <= ch;
    assert(k * ch >= 0) by (nonlinear_arith) requires 0 <= k, 0 <= ch;
}

/// One task of the lineitem pass: the totals of each of its chunks.
pub struct ChunkTask {
    pub cols: Cols,
    pub dir: Arc<Dir>,
    pub pat: &'static [u8],
    pub plen: usize,
    pub t: usize,
    pub nt: usize,
    pub ch: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

/// Chunk `x` of task `t` of `nt`.
pub open spec fn chunk_of(t: int, nt: int, x: int) -> int { x * nt + t }

impl WorkerTask for ChunkTask {
    type Output = (Vec<Acc>, bool);

    open spec fn pre(&self) -> bool {
        &&& scan_ok(self.cols, *self.dir, self.sv@, self.ps@)
        &&& self.pat@ == typ_of(self.ps@) && self.plen == self.pat@.len()
        &&& self.t < self.nt && self.nt <= MAX_WORKERS
    }

    open spec fn post(&self, out: (Vec<Acc>, bool)) -> bool {
        &&& out.1 ==> out.0@.len() == PER_TASK
        &&& out.1 ==> forall|x: int| 0 <= x < PER_TASK ==> acc_ok(#[trigger] out.0@[x], self.sv@, self.ps@,
                chunk_at(chunk_of(self.t as int, self.nt as int, x), self.ch as int, self.cols.nl as int),
                chunk_at(chunk_of(self.t as int, self.nt as int, x) + 1, self.ch as int, self.cols.nl as int))
        &&& (*self.dir).oix.mode != GUESS ==> out.1
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.t as u64, self.nt as u64)
    }

    fn run(self) -> (out: (Vec<Acc>, bool)) {
        let d: &Dir = &*self.dir;
        let c = &self.cols;
        let ghost (sv, ps) = (self.sv@, self.ps@);
        let mut out: Vec<Acc> = Vec::with_capacity(PER_TASK);
        let mut u1 = Box::new([0u32; BLOCK]);
        let mut u2 = Box::new([0u32; BLOCK]);
        let mut b3 = Box::new([0usize; BLOCK]);
        let mut b4 = Box::new([0usize; BLOCK]);
        let mut b5 = Box::new([0usize; BLOCK]);
        let mut b6 = Box::new([0usize; BLOCK]);
        let nl = c.nl;
        let mut x: usize = 0;
        while x < PER_TASK
            invariant
                scan_ok(*c, *d, sv, ps), self.pat@ == typ_of(ps), self.plen == self.pat@.len(), *d == *self.dir,
                *c == self.cols, sv == self.sv@, ps == self.ps@, nl == c.nl,
                self.t < self.nt, self.nt <= MAX_WORKERS, x <= PER_TASK, out@.len() == x,
                forall|y: int| 0 <= y < x ==> acc_ok(#[trigger] out@[y], sv, ps,
                    chunk_at(chunk_of(self.t as int, self.nt as int, y), self.ch as int, nl as int),
                    chunk_at(chunk_of(self.t as int, self.nt as int, y) + 1, self.ch as int, nl as int)),
            decreases PER_TASK - x,
        {
            proof { assert(x * self.nt + self.t < PER_TASK * MAX_WORKERS) by (nonlinear_arith) requires x < PER_TASK, self.t < self.nt, self.nt <= MAX_WORKERS; }
            let k = x * self.nt + self.t;
            let lo = chunk_exec(k, self.ch, nl);
            let hi = chunk_exec(k + 1, self.ch, nl);
            proof { lemma_chunk_mono(k as int, self.ch as int, nl as int); }
            let r = if d.ofirst {
                scan_range_o(c, d, lo, hi, &mut *b3, &mut *b4, &mut *b5, &mut *b6, Ghost(sv), Ghost(ps))
            } else {
                scan_range(c, d, self.pat, self.plen, lo, hi, &mut *u1, &mut *u2, &mut *b3, &mut *b4, &mut *b5, Ghost(sv), Ghost(ps))
            };
            match r {
                Some(a) => {
                    let ghost out0 = out@;
                    out.push(a);
                    proof {
                        assert forall|y: int| 0 <= y < x + 1 implies acc_ok(#[trigger] out@[y], sv, ps,
                            chunk_at(chunk_of(self.t as int, self.nt as int, y), self.ch as int, nl as int),
                            chunk_at(chunk_of(self.t as int, self.nt as int, y) + 1, self.ch as int, nl as int)) by {
                            if y < x { assert(out@[y] == out0[y]); }
                        }
                    }
                },
                None => { return (out, false); },
            }
            x = x + 1;
        }
        (out, true)
    }
}

/// Every task's chunks are done, with their totals.
pub open spec fn merged_ok(tasks0: Seq<ChunkTask>, outs0: Seq<(Vec<Acc>, bool)>, nt: usize, sv: StoresView, ps: Seq<Literal>,
    c: Cols, ch: usize) -> bool {
    forall|v: int| 0 <= v < nt ==> (#[trigger] tasks0[v]).post(outs0[v]) && outs0[v].1
        && tasks0[v].sv@ == sv && tasks0[v].ps@ == ps && tasks0[v].cols == c
        && tasks0[v].t == v && tasks0[v].nt == nt && tasks0[v].ch == ch
}

/// The lineitem pass: the totals of all lineitem rows.
pub fn line_pass(c: Cols, dir: Arc<Dir>, pat: &'static [u8], plen: usize, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<Option<Acc>, WorkerFailure>)
    requires
        scan_ok(c, *dir, sv, ps), pat@ == typ_of(ps), plen == pat@.len(), 1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(Some(a)) ==> acc_ok(a, sv, ps, 0, n_l(sv) as int),
        (*dir).oix.mode != GUESS ==> !(r matches Ok(None)),
{
    let nl = c.nl;
    if workers == 1 {
        let mut b3 = Box::new([0usize; SBLK]);
        let mut b4 = Box::new([0usize; SBLK]);
        let mut b5 = Box::new([0usize; SBLK]);
        if dir.ofirst {
            let mut b6 = Box::new([0usize; SBLK]);
            let acc = scan_range_o(&c, &*dir, 0, nl, &mut *b3, &mut *b4, &mut *b5, &mut *b6, Ghost(sv), Ghost(ps));
            return Ok(acc);
        }
        let mut u1 = Box::new([0u32; SBLK]);
        let mut u2 = Box::new([0u32; SBLK]);
        let acc = scan_range(&c, &*dir, pat, plen, 0, nl, &mut *u1, &mut *u2, &mut *b3, &mut *b4, &mut *b5,
            Ghost(sv), Ghost(ps));
        return Ok(acc);
    }
    let nt = workers;
    let nch = nt * PER_TASK;
    proof { assert(nl / nch <= nl / 2) by (nonlinear_arith) requires nch >= 2, nl >= 0; }
    let ch = nl / nch + 1;
    proof {
        assert(ch * nch >= nl) by (nonlinear_arith) requires ch == nl / nch + 1, nch > 0;
    }
    let mut tasks: Vec<ChunkTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            scan_ok(c, *dir, sv, ps), pat@ == typ_of(ps), plen == pat@.len(), nt == workers, 1 <= workers <= MAX_WORKERS,
            t <= nt, tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && tasks@[u].sv@ == sv && tasks@[u].ps@ == ps
                && *tasks@[u].dir == *dir && tasks@[u].cols == c && tasks@[u].t == u && tasks@[u].nt == nt && tasks@[u].ch == ch,
        decreases nt - t,
    {
        let task = ChunkTask { cols: c, dir: dir.clone(), pat, plen, t, nt, ch, sv: Ghost(sv), ps: Ghost(ps) };
        tasks.push(task);
        t = t + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|u: int| 0 <= u < nt implies tasks0[u].post(#[trigger] outs0[u]) by {}
    }
    let mut ok = true;
    let mut u: usize = 0;
    while u < nt
        invariant
            u <= nt, outs@ == outs0, outs0.len() == nt, tasks0.len() == nt,
            forall|v: int| 0 <= v < nt ==> (#[trigger] tasks0[v]).post(outs0[v]),
            ok ==> forall|v: int| 0 <= v < u ==> (#[trigger] outs0[v]).1,
            !ok ==> (*dir).oix.mode == GUESS,
            forall|v: int| 0 <= v < nt ==> *(#[trigger] tasks0[v]).dir == *dir,
            forall|v: int| 0 <= v < nt ==> (#[trigger] tasks0[v]).sv@ == sv && tasks0[v].ps@ == ps && tasks0[v].cols == c
                && tasks0[v].t == v && tasks0[v].nt == nt && tasks0[v].ch == ch,
        decreases nt - u,
    {
        if !outs[u].1 {
            proof { assert(tasks0[u as int].post(outs0[u as int])); }
            ok = false;
        }
        u = u + 1;
    }
    if !ok {
        return Ok(None);
    }
    // merge in chunk order: chunk x * nt + t is entry x of task t
    proof {
        assert(merged_ok(tasks0, outs0, nt, sv, ps, c, ch));
        assert(0 * nt == 0);
        assert(0 * ch == 0);
        assert(chunk_at(0, ch as int, nl as int) == 0);
    }
    let mut acc = acc_zero(Ghost(sv), Ghost(ps), Ghost(0));
    proof { assert(acc_ok(acc, sv, ps, 0, chunk_at((0 * nt) as int, ch as int, nl as int))); }
    let mut x: usize = 0;
    while x < PER_TASK
        invariant
            x <= PER_TASK, outs@ == outs0, outs0.len() == nt, tasks0.len() == nt, nt == workers, 1 <= workers <= MAX_WORKERS,
            nch == nt * PER_TASK, ch * nch >= nl, nl == c.nl, nl == n_l(sv),
            merged_ok(tasks0, outs0, nt, sv, ps, c, ch),
            acc_ok(acc, sv, ps, 0, chunk_at((x * nt) as int, ch as int, nl as int)),
        decreases PER_TASK - x,
    {
        let mut v: usize = 0;
        while v < nt
            invariant
                x < PER_TASK, v <= nt, outs@ == outs0, outs0.len() == nt, tasks0.len() == nt, nt == workers,
                1 <= workers <= MAX_WORKERS, nl == c.nl, nch == nt * PER_TASK, ch * nch >= nl, nl == n_l(sv),
                merged_ok(tasks0, outs0, nt, sv, ps, c, ch),
                acc_ok(acc, sv, ps, 0, chunk_at((x * nt + v) as int, ch as int, nl as int)),
            decreases nt - v,
        {
            proof {
                assert(tasks0[v as int].post(outs0[v as int]) && outs0[v as int].1 && tasks0[v as int].t == v
                    && tasks0[v as int].nt == nt && tasks0[v as int].ch == ch && tasks0[v as int].cols == c
                    && tasks0[v as int].sv@ == sv && tasks0[v as int].ps@ == ps);
                assert(outs0[v as int].0@.len() == PER_TASK);
                assert(chunk_of(v as int, nt as int, x as int) == x * nt + v);
                lemma_chunk_mono((x * nt + v) as int, ch as int, nl as int);
                assert(x * nt + v + 1 <= nch) by (nonlinear_arith) requires x < PER_TASK, v < nt, nch == nt * PER_TASK;
                assert(acc_ok(outs0[v as int].0@[x as int], sv, ps,
                    chunk_at((x * nt + v) as int, ch as int, nl as int), chunk_at((x * nt + v + 1) as int, ch as int, nl as int)));
            }
            let part = outs[v].0[x];
            acc = acc_merge(acc, part, Ghost(sv), Ghost(ps), Ghost(0),
                Ghost(chunk_at((x * nt + v) as int, ch as int, nl as int)), Ghost(chunk_at((x * nt + v + 1) as int, ch as int, nl as int)));
            v = v + 1;
        }
        proof { assert((x * nt + nt) as int == ((x + 1) * nt) as int) by (nonlinear_arith); }
        x = x + 1;
    }
    proof {
        assert((PER_TASK * nt) * ch >= nl) by (nonlinear_arith) requires ch * nch >= nl, nch == nt * PER_TASK;
        assert(chunk_at((PER_TASK * nt) as int, ch as int, nl as int) == nl);
    }
    Ok(Some(acc))
}

/// The candidate rows `s[x..x + k]` into `out`.
fn copy_cands<const N: usize>(s: &Vec<usize>, m: usize, x: usize, k: usize, out: &mut [usize; N])
    requires m == s@.len(), x + k <= m, k <= N, old(out)@.len() == N,
    ensures final(out)@.len() == N, forall|j: int| 0 <= j < k ==> #[trigger] final(out)@[j] == s@[x + j],
    no_unwind
{
    let mut i: usize = 0;
    while i < k
        invariant i <= k, k <= N, m == s@.len(), x + k <= m, out@.len() == N,
            forall|j: int| 0 <= j < i ==> #[trigger] out@[j] == s@[x + j],
        decreases k - i,
    {
        out[i] = s[x + i];
        i = i + 1;
    }
}

/// The first row of the slice of a candidate list that starts at entry `x` (`m` entries over the rows `0..n`).
pub open spec fn rstart(g: Seq<usize>, m: int, x: int, n: int) -> int {
    if x == 0 { 0 } else if x < m { g[x] as int } else { n }
}

fn rstart_exec(g: &Vec<usize>, m: usize, x: usize, n: usize) -> (r: usize)
    requires m == g@.len(), x <= m,
    ensures r as int == rstart(g@, m as int, x as int, n as int),
{
    if x == 0 { 0 } else if x < m { g[x] } else { n }
}

/// One task of the candidate pass: the totals of the lineitem rows `lo..hi` from the entries `xa..xb` of the list of
/// the rows whose part matches.
pub struct CandTask {
    pub cols: Cols,
    pub dir: Arc<Dir>,
    pub g: Arc<Vec<usize>>,
    pub m: usize,
    pub xa: usize,
    pub xb: usize,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for CandTask {
    type Output = Option<Acc>;

    open spec fn pre(&self) -> bool {
        &&& scan_ok(self.cols, *self.dir, self.sv@, self.ps@)
        &&& self.m == (*self.g)@.len()
        &&& clist_ok((*self.g)@, self.m as int, self.sv@, self.ps@, 0, self.cols.nl as int)
        &&& self.xa <= self.xb <= self.m
        &&& self.lo == rstart((*self.g)@, self.m as int, self.xa as int, self.cols.nl as int)
        &&& (self.hi == rstart((*self.g)@, self.m as int, self.xb as int, self.cols.nl as int)
            || (self.xb == self.m && self.hi == self.cols.nl))
        &&& self.lo <= self.hi <= self.cols.nl
    }

    open spec fn post(&self, out: Option<Acc>) -> bool {
        &&& out matches Some(a) ==> acc_ok(a, self.sv@, self.ps@, self.lo as int, self.hi as int)
        &&& (*self.dir).oix.mode != GUESS ==> out is Some
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    #[verifier::rlimit(80)]
    fn run(self) -> (out: Option<Acc>) {
        let d: &Dir = &*self.dir;
        let c = &self.cols;
        let ghost (sv, ps) = (self.sv@, self.ps@);
        let s: &Vec<usize> = &*self.g;
        let m = self.m;
        let xb = self.xb;
        let lo = self.lo;
        let hi = self.hi;
        let ghost nl = c.nl as int;
        let mut b3 = Box::new([0usize; BLOCK]);
        let mut b4 = Box::new([0usize; BLOCK]);
        let mut b5 = Box::new([0usize; BLOCK]);
        let mut acc = acc_zero(Ghost(sv), Ghost(ps), Ghost(lo as int));
        let mut b = lo;
        let mut x: usize = self.xa;
        proof {
            assert forall|y: int| 0 <= y < x implies #[trigger] s@[y] < b by {
                if x < m { assert(s@[y] < s@[x as int]); }
            }
            if x < xb { assert(x < m); }
        }
        // blocks of up to BLOCK candidates; a block's rows run to the next block's first candidate
        while x < xb
            invariant
                scan_ok(*c, *d, sv, ps), *d == *self.dir, lo <= b <= hi, hi <= c.nl, x <= xb, xb <= m, m == s@.len(),
                nl == c.nl, clist_ok(s@, m as int, sv, ps, 0, nl),
                xb < m ==> hi == rstart(s@, m as int, xb as int, nl),
                (0 < xb && xb == m) ==> hi == nl,
                acc_ok(acc, sv, ps, lo as int, b as int),
                x < xb ==> b <= s@[x as int],
                forall|y: int| 0 <= y < x ==> #[trigger] s@[y] < b,
                b3@.len() == BLOCK, b4@.len() == BLOCK, b5@.len() == BLOCK,
            decreases xb - x,
        {
            let k = if xb - x > BLOCK { BLOCK } else { xb - x };
            let e = if x + k < xb { s[x + k] } else { hi };
            copy_cands(s, m, x, k, &mut *b3);
            proof {
                assert forall|j1: int, j2: int| 0 <= j1 < j2 < k implies b3@[j1] < b3@[j2] by {
                    assert(b3@[j1] == s@[x + j1] && b3@[j2] == s@[x + j2]);
                }
                assert forall|j: int| 0 <= j < k implies b <= #[trigger] b3@[j] < e by {
                    assert(b3@[j] == s@[x + j]);
                    if j > 0 { assert(s@[x as int] < s@[x + j]); }
                    if x + k < xb { assert(s@[x + j] < s@[(x + k) as int]); }
                    else if xb < m { assert(s@[x + j] < s@[xb as int]); }
                    else { assert(s@[x + j] < nl); }
                }
                assert(list_ok(b3@, k as int, b as int, e as int));
                assert forall|r: int| b <= r < e && #[trigger] line_q(sv, ps, r) implies exists|j: int| 0 <= j < k && b3@[j] == r by {
                    lemma_q_part(sv, ps, r);
                    let y = choose|y: int| 0 <= y < m && s@[y] == r;
                    if y < x { assert(s@[y] < b); }
                    if y >= x + k {
                        if x + k < xb {
                            if y > x + k { assert(s@[(x + k) as int] < s@[y]); }
                        } else {
                            assert(xb < m);
                            if y > xb { assert(s@[xb as int] < s@[y]); }
                        }
                    }
                    assert(b3@[y - x] == s@[y]);
                }
                assert forall|j: int| 0 <= j < k implies part_q(sv, ps, #[trigger] b3@[j] as int) by {
                    assert(b3@[j] == s@[x + j]);
                }
            }
            proof {
                assert(b <= e) by {
                    if x + k < xb { assert(s@[x as int] <= s@[(x + k) as int]); }
                }
                assert(e <= hi) by {
                    if x + k < xb {
                        if xb < m { assert(s@[(x + k) as int] < s@[xb as int]); }
                    }
                }
            }
            let (m2, ok) = stage2(c, d, &*b3, k, b, e, &mut *b4, &mut *b5, Ghost(sv), Ghost(ps));
            if !ok {
                return None;
            }
            acc = stage3(c, d, &*b4, &*b5, m2, b, e, acc, d.osel, Ghost(sv), Ghost(ps), Ghost(lo as int));
            proof {
                assert forall|y: int| 0 <= y < x + k implies #[trigger] s@[y] < e by {
                    if y < x { assert(s@[y] < b); }
                    else if x + k < xb { assert(s@[y] < s@[(x + k) as int]); }
                    else if xb < m { assert(s@[y] < s@[xb as int]); }
                    else { assert(s@[y] < nl); }
                }
                if x + k < xb { assert(x + k < m); }
            }
            b = e;
            x = x + k;
        }
        proof {
            assert forall|r: int| b <= r < hi implies !#[trigger] line_q(sv, ps, r) by {
                if line_q(sv, ps, r) {
                    lemma_q_part(sv, ps, r);
                    let y = choose|y: int| 0 <= y < m && s@[y] == r;
                    if y < x { assert(s@[y] < b); }
                    else {
                        assert(xb < m);
                        if xb > 0 && y > xb { assert(s@[xb as int] < s@[y]); }
                    }
                }
            }
            lemma_acc_gap(acc, sv, ps, lo as int, b as int, hi as int);
        }
        Some(acc)
    }
}

/// The task lists of the semi-join pass appended in range order: the matching rows of all lineitem rows.
fn concat_cands(cl: Vec<Vec<usize>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(n): Ghost<int>)
    -> (g: Vec<usize>)
    requires cands_ok(cl@, sv, ps, n), 0 <= n,
    ensures clist_ok(g@, g@.len() as int, sv, ps, 0, n),
{
    let nt = cl.len();
    let ghost cl0 = cl@;
    let mut cl = cl;
    let mut g: Vec<usize> = Vec::new();
    let mut t: usize = 0;
    proof { lemma_split(n, nt as int, 0); }
    while t < nt
        invariant
            cands_ok(cl0, sv, ps, n), nt == cl0.len(), 0 <= n, t <= nt, cl@ == cl0.subrange(t as int, nt as int),
            clist_ok(g@, g@.len() as int, sv, ps, 0, split_at(n, nt as int, t as int)),
        decreases nt - t,
    {
        proof { lemma_split(n, nt as int, t as int); }
        let ghost (a, z) = (split_at(n, nt as int, t as int), split_at(n, nt as int, t + 1));
        let mut v = cl.remove(0);
        proof {
            assert(v == cl0[t as int]);
            assert(cl@ == cl0.subrange(t + 1, nt as int));
            assert(clist_ok(v@, v@.len() as int, sv, ps, a, z));
        }
        let ghost g0 = g@;
        let ghost v0 = v@;
        g.append(&mut v);
        proof {
            assert(g@ == g0 + v0);
            let m0 = g0.len() as int;
            assert forall|x: int| 0 <= x < g@.len() implies 0 <= #[trigger] g@[x] < z && part_q(sv, ps, g@[x] as int) by {
                if x < m0 { assert(g@[x] == g0[x]); } else { assert(g@[x] == v0[x - m0]); }
            }
            assert forall|x: int, y: int| 0 <= x < y < g@.len() implies g@[x] < g@[y] by {
                if y < m0 { assert(g@[x] == g0[x] && g@[y] == g0[y]); }
                else if x >= m0 { assert(g@[x] == v0[x - m0] && g@[y] == v0[y - m0]); }
                else { assert(g@[x] == g0[x] && g@[y] == v0[y - m0]); assert(g0[x] < a); }
            }
            assert forall|r: int| 0 <= r < z && #[trigger] part_q(sv, ps, r) implies exists|x: int| 0 <= x < g@.len() && g@[x] == r by {
                if r < a {
                    let x = choose|x: int| 0 <= x < m0 && g0[x] == r;
                    assert(g@[x] == g0[x]);
                } else {
                    let x = choose|x: int| 0 <= x < v0.len() && v0[x] == r;
                    assert(g@[m0 + x] == v0[x]);
                }
            }
        }
        t = t + 1;
    }
    proof { lemma_split(n, nt as int, (nt - 1) as int); }
    g
}

/// The lineitem pass over the candidate rows of the semi-join pass: their list split into `workers` slices of equal
/// counts (whatever stretch of rows they gather in), merged in row order.
pub fn cand_pass(c: Cols, dir: Arc<Dir>, cl: Vec<Vec<usize>>, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<Option<Acc>, WorkerFailure>)
    requires scan_ok(c, *dir, sv, ps), cands_ok(cl@, sv, ps, n_l(sv) as int), 1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(Some(a)) ==> acc_ok(a, sv, ps, 0, n_l(sv) as int),
        (*dir).oix.mode != GUESS ==> !(r matches Ok(None)),
{
    let n = c.nl;
    let g = concat_cands(cl, Ghost(sv), Ghost(ps), Ghost(n as int));
    let m = g.len();
    let g = Arc::new(g);
    let w = workers;
    let mut tasks: Vec<CandTask> = Vec::new();
    let mut xa: usize = 0;
    let mut k: usize = 0;
    proof { lemma_split(m as int, w as int, 0); }
    while k < w
        invariant
            scan_ok(c, *dir, sv, ps), n == c.nl, n == n_l(sv), m == (*g)@.len(), 1 <= w <= MAX_WORKERS,
            clist_ok((*g)@, m as int, sv, ps, 0, n as int),
            k <= w, tasks@.len() == k, xa == split_at(m as int, w as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && tasks@[t].sv@ == sv && tasks@[t].ps@ == ps
                && *tasks@[t].dir == *dir
                && tasks@[t].lo == rstart((*g)@, m as int, split_at(m as int, w as int, t), n as int)
                && (t + 1 < w ==> tasks@[t].hi == rstart((*g)@, m as int, split_at(m as int, w as int, t + 1), n as int))
                && (t + 1 == w ==> tasks@[t].hi == n),
        decreases w - k,
    {
        proof { lemma_split(m as int, w as int, k as int); }
        let xb = xa + m / w + if k < m % w { 1 } else { 0 };
        let lo = rstart_exec(&*g, m, xa, n);
        let hi = if k + 1 == w { n } else { rstart_exec(&*g, m, xb, n) };
        proof {
            lemma_split(m as int, w as int, k as int);
            if k + 1 == w { assert(xb == m); }
            let gs = (*g)@;
            // the slice start is at most its end
            if xa > 0 && xa < m && xb < m && xa < xb { assert(gs[xa as int] < gs[xb as int]); }
            if xa > 0 && xa < m { assert(gs[xa as int] < n); }
            if 0 < xb && xb < m { assert(gs[xb as int] < n); }
        }
        tasks.push(CandTask { cols: c, dir: dir.clone(), g: g.clone(), m, xa, xb, lo, hi, sv: Ghost(sv), ps: Ghost(ps) });
        xa = xb;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let mut acc = acc_zero(Ghost(sv), Ghost(ps), Ghost(0));
    let mut t: usize = 0;
    while t < w
        invariant
            t <= w, outs@.len() == w, tasks0.len() == w, 1 <= w <= MAX_WORKERS, n == n_l(sv), m == (*g)@.len(),
            forall|u: int| 0 <= u < w ==> (#[trigger] tasks0[u]).post(outs@[u]) && tasks0[u].sv@ == sv && tasks0[u].ps@ == ps
                && *tasks0[u].dir == *dir
                && tasks0[u].lo == rstart((*g)@, m as int, split_at(m as int, w as int, u), n as int)
                && (u + 1 < w ==> tasks0[u].hi == rstart((*g)@, m as int, split_at(m as int, w as int, u + 1), n as int))
                && (u + 1 == w ==> tasks0[u].hi == n),
            t == 0 ==> acc_ok(acc, sv, ps, 0, 0),
            t > 0 ==> acc_ok(acc, sv, ps, 0, tasks0[t - 1].hi as int),
        decreases w - t,
    {
        proof {
            lemma_split(m as int, w as int, 0);
            assert(tasks0[t as int].post(outs@[t as int]));
            if t == 0 { assert(split_at(m as int, w as int, 0) == 0); }
            else { assert(tasks0[t - 1].hi == tasks0[t as int].lo); }
        }
        match outs[t] {
            Some(a) => {
                acc = acc_merge(acc, a, Ghost(sv), Ghost(ps), Ghost(0), Ghost(tasks0[t as int].lo as int),
                    Ghost(tasks0[t as int].hi as int));
            },
            None => { return Ok(None); },
        }
        t = t + 1;
    }
    proof { assert(tasks0[w - 1].hi == n); }
    Ok(Some(acc))
}

} // verus!
