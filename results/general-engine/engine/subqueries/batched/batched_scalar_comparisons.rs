//! A correlated scalar comparison `e op (SELECT agg ..)` with precomputed scalars (`subquery_conjunct_plans::SubEntry::IxAgg` with an
//! `AggPre`) answered for a whole list of full tuples on worker tasks. When `e` is a typed column of a base input and
//! the precomputed scalars are numbers of one scale (or integers, or dates), every scalar becomes an `i128`
//! threshold at a common scale (`thr`, NULL marked in `tnull`) and `e`'s keys are scaled to it (`emul`); a task then
//! finds, per tuple, the outer key row among the precomputed ids (binary search) and compares the two keys
//! (`ajob_at`, `no_unwind`). A tuple whose outer key row has no precomputed scalar makes the whole batch decline.
//! The comparison of the keys is the SQL comparison of the values (`lemma_num_align`), so the task's answer is the
//! conjunct's truth on the tuple (`ajob_answers`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::numeric::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::storage_access::typed_column_reads::*;
use crate::agent::subqueries::batched::batched_subquery_conjuncts::{
    OSrc, osrc_wf, osrc_key, osrc_val, osrc_i64, osrc_get, lemma_osrc_val, all_full, input_of, copy_cols, osrc_of
};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use crate::agent::planning::subquery_conjunct_plans::{
    AggPre, IxAggPlan, SubEntry, Subs, agg_pre_ok, cmp3, ixagg_ok, ixagg_scalar, sub_entry_ok, subs_ok
};

verus! {

/// Largest factor `e`'s keys are scaled by.
pub const EMUL_MAX: i128 = 1_000_000_000_000_000_000;

// ------------------------------------------------------------------------------------------- the job

/// Per tuple `i`: the outer key row `cols[kslot][i]`, its entry `x` (`ids[x]`), the threshold `thr[x]` (NULL when
/// `tnull[x]`) compared with `e`'s key times `emul` (`lhs op thr`, or `thr op lhs` when `flip`).
pub struct AggJob {
    pub kslot: usize,
    pub ids: Vec<u32>,
    pub thr: Vec<i128>,
    pub tnull: Vec<bool>,
    pub esrc: OSrc,
    pub efam: TyFam,
    pub emul: i128,
    pub op: CmpOp,
    pub flip: bool,
}

pub open spec fn ajob_wf(job: AggJob, cols: Seq<Vec<u32>>, n: nat) -> bool {
    &&& job.kslot < cols.len()
    &&& cols[job.kslot as int]@.len() == n
    &&& job.thr@.len() == job.ids@.len()
    &&& job.tnull@.len() == job.ids@.len()
    &&& osrc_wf(job.esrc, job.efam, cols, n)
    &&& job.esrc is Col
    &&& osrc_i64(job.esrc)
    &&& 1 <= job.emul <= EMUL_MAX
}

pub open spec fn ekey(job: AggJob, cols: Seq<Vec<u32>>, i: int) -> int {
    osrc_key(job.esrc, cols, i)->Some_0
}

pub open spec fn ajob_truth(job: AggJob, cols: Seq<Vec<u32>>, i: int, x: int) -> bool {
    &&& !job.tnull@[x]
    &&& if job.flip { key_cmp(job.op, job.thr@[x] as int, ekey(job, cols, i) * job.emul) }
        else { key_cmp(job.op, ekey(job, cols, i) * job.emul, job.thr@[x] as int) }
}

/// Answer `o` of tuple `i`: 0 (no entry), else 1 / 2 for `False` / `True` through some entry of the outer key row.
pub open spec fn ajob_out(job: AggJob, cols: Seq<Vec<u32>>, i: int, o: u8) -> bool {
    o == 0 || exists|x: int| 0 <= x < job.ids@.len() && job.ids@[x] == cols[job.kslot as int]@[i]
        && o == (if ajob_truth(job, cols, i, x) { 2u8 } else { 1u8 })
}

pub fn ajob_at(job: &AggJob, cols: &Vec<Vec<u32>>, i: usize, Ghost(n): Ghost<nat>) -> (o: u8)
    requires
        ajob_wf(*job, cols@, n),
        i < n,
    ensures
        ajob_out(*job, cols@, i as int, o),
    no_unwind
{
    let key = cols[job.kslot][i];
    let mut lo: usize = 0;
    let mut hi: usize = job.ids.len();
    let mut found: usize = 0;
    let mut got = false;
    while lo < hi && !got
        invariant
            lo <= hi <= job.ids@.len(),
            got ==> found < job.ids@.len() && job.ids@[found as int] == key,
        decreases hi - lo + (if got { 0int } else { 1int }),
    {
        let mid = lo + (hi - lo) / 2;
        let v = job.ids[mid];
        if v == key {
            found = mid;
            got = true;
        } else if v < key {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if !got {
        return 0;
    }
    let a = match osrc_get(&job.esrc, cols, i, Ghost(job.efam), Ghost(n)) {
        Some(a) => a,
        None => { return 0; },
    };
    proof {
        assert(osrc_key(job.esrc, cols@, i as int) == Some(a as int));
    }
    if job.tnull[found] {
        proof {
            assert(!ajob_truth(*job, cols@, i as int, found as int));
        }
        return 1;
    }
    proof {
        match job.esrc {
            OSrc::Col { slot, col } => {
                assert(i64::MIN <= a <= i64::MAX) by {
                    assert(tycol_wf(col));
                    assert(!(col.data is W128));
                    assert((cols@[slot as int]@[i as int] as int) < col.n);
                }
            },
            _ => {},
        }
        assert(-0x8000_0000_0000_0000_0000_0000_0000_0000 < a * job.emul < 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff) by (nonlinear_arith)
            requires i64::MIN <= a <= i64::MAX, 1 <= job.emul <= EMUL_MAX;
    }
    let lhs: i128 = a * job.emul;
    let t = job.thr[found];
    let b = if job.flip { key_cmp_exec(job.op, t, lhs) } else { key_cmp_exec(job.op, lhs, t) };
    proof {
        assert(ekey(*job, cols@, i as int) == a as int);
        assert(b == ajob_truth(*job, cols@, i as int, found as int));
    }
    if b { 2 } else { 1 }
}

// ------------------------------------------------------------------------------------------- the tasks

/// The answers of tuples `lo .. hi`.
pub struct AggTask {
    pub job: Arc<AggJob>,
    pub cols: Arc<Vec<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub n: usize,
    pub out: Vec<u8>,
}

impl WorkerTask for AggTask {
    type Output = Vec<u8>;

    open spec fn pre(&self) -> bool {
        &&& ajob_wf(*self.job, (*self.cols)@, self.n as nat)
        &&& self.lo <= self.hi <= self.n
        &&& self.out@.len() == self.hi - self.lo
    }

    open spec fn post(&self, o: Vec<u8>) -> bool {
        &&& o@.len() == self.hi - self.lo
        &&& forall|i: int| self.lo <= i < self.hi ==> #[trigger] ajob_out(*self.job, (*self.cols)@, i, o@[i - self.lo])
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: Vec<u8>) {
        let AggTask { job, cols, lo, hi, n, out } = self;
        let mut out = out;
        let jr: &AggJob = &*job;
        let cr: &Vec<Vec<u32>> = &*cols;
        let mut i = lo;
        while i < hi
            invariant
                ajob_wf(*jr, cr@, n as nat),
                lo <= i <= hi <= n,
                out@.len() == hi - lo,
                forall|y: int| lo <= y < i ==> #[trigger] ajob_out(*jr, cr@, y, out@[y - lo]),
            decreases hi - i,
        {
            let o = ajob_at(jr, cr, i, Ghost(n as nat));
            let ghost before = out@;
            put(&mut out, i - lo, o);
            proof {
                assert forall|y: int| lo <= y < i + 1 implies #[trigger] ajob_out(*jr, cr@, y, out@[y - lo]) by {
                    if y < i {
                        assert(out@[y - lo] == before[y - lo]);
                    }
                }
            }
            i = i + 1;
        }
        out
    }
}

pub open spec fn ajob_res(job: AggJob, cols: Seq<Vec<u32>>, i: int, b: bool) -> bool {
    exists|x: int| 0 <= x < job.ids@.len() && job.ids@[x] == cols[job.kslot as int]@[i] && b == ajob_truth(job, cols, i, x)
}

/// The answers for every tuple, on up to `workers` tasks (`None`: a tuple without an entry, or the workers failed).
pub fn run_ajob(job: AggJob, cols: Vec<Vec<u32>>, n: usize, workers: usize, dispatch: &mut Dispatch) -> (r: Option<Vec<bool>>)
    requires
        ajob_wf(job, cols@, n as nat),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> m@.len() == n && forall|i: int| 0 <= i < n ==> #[trigger] ajob_res(job, cols@, i, m@[i]),
{
    let ghost jg = job;
    let ghost cg = cols@;
    let chunk: usize = 16384;
    let mut nt: usize = n / chunk;
    if nt > workers {
        nt = workers;
    }
    if nt < 1 {
        nt = 1;
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1, n >= 0;
    }
    let ja = Arc::new(job);
    let ca = Arc::new(cols);
    let mut tasks: Vec<AggTask> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            *ja == jg,
            (*ca)@ == cg,
            ajob_wf(jg, cg, n as nat),
            tasks@.len() == i,
            forall|y: int| 0 <= y < i ==> {
                &&& (#[trigger] tasks@[y]).pre()
                &&& *tasks@[y].job == jg
                &&& (*tasks@[y].cols)@ == cg
                &&& tasks@[y].lo == y * size
                &&& tasks@[y].hi == if y + 1 == nt { n as int } else { (y + 1) * size }
            },
        decreases nt - i,
    {
        proof {
            assert(i * size <= n) by (nonlinear_arith) requires i < nt, size * nt <= n, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= n) by (nonlinear_arith) requires i + 1 < nt, size * nt <= n, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { n } else { lo + size };
        let out: Vec<u8> = crate::gendb_entry::work::filled(hi - lo, 0u8);
        tasks.push(AggTask { job: ja.clone(), cols: ca.clone(), lo, hi, n, out });
        i = i + 1;
    }
    let ghost tg = tasks@;
    let outs: Vec<Vec<u8>> = match fork_join(dispatch, tasks) {
        Ok(v) => v,
        Err(_) => { return None; },
    };
    proof {
        assert forall|y: int| 0 <= y < nt implies #[trigger] tg[y].post(outs@[y]) by {}
    }
    let mut m: Vec<bool> = Vec::with_capacity(n);
    let mut y: usize = 0;
    while y < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            outs@.len() == nt,
            tg.len() == nt,
            y <= nt,
            y < nt ==> m@.len() == y * size,
            y == nt ==> m@.len() == n,
            forall|z: int| 0 <= z < nt ==> {
                &&& #[trigger] tg[z].post(outs@[z])
                &&& *tg[z].job == jg
                &&& (*tg[z].cols)@ == cg
                &&& tg[z].lo == z * size
                &&& tg[z].hi == if z + 1 == nt { n as int } else { (z + 1) * size }
            },
            forall|i2: int| 0 <= i2 < m@.len() ==> #[trigger] ajob_res(jg, cg, i2, m@[i2]),
        decreases nt - y,
    {
        let o = &outs[y];
        proof {
            assert(tg[y as int].post(outs@[y as int]));
            assert((y + 1) * size == y * size + size) by (nonlinear_arith);
            if y + 1 < nt {
                assert((y + 1) * size <= n) by (nonlinear_arith) requires y + 1 < nt, size * nt <= n, size >= 0;
            }
        }
        let len = o.len();
        let ghost k0 = m@.len();
        let mut z: usize = 0;
        while z < len
            invariant
                len == o@.len(),
                z <= len,
                m@.len() == k0 + z,
                k0 == y * size,
                *o == outs@[y as int],
                tg[y as int].post(outs@[y as int]),
                tg[y as int].lo == k0,
                *tg[y as int].job == jg,
                (*tg[y as int].cols)@ == cg,
                forall|i2: int| 0 <= i2 < m@.len() ==> #[trigger] ajob_res(jg, cg, i2, m@[i2]),
            decreases len - z,
        {
            let v = o[z];
            proof {
                let lo = tg[y as int].lo as int;
                assert(ajob_out(jg, cg, k0 + z, o@[(k0 + z) - lo]));
            }
            if v == 0 {
                return None;
            }
            let ghost mb = m@;
            m.push(v == 2);
            proof {
                assert forall|i2: int| 0 <= i2 < m@.len() implies #[trigger] ajob_res(jg, cg, i2, m@[i2]) by {
                    if i2 < mb.len() {
                        assert(m@[i2] == mb[i2]);
                    } else {
                        let lo = tg[y as int].lo as int;
                        assert(ajob_out(jg, cg, k0 + z, o@[(k0 + z) - lo]));
                        let x = choose|x: int| 0 <= x < jg.ids@.len() && jg.ids@[x] == cg[jg.kslot as int]@[k0 + z]
                            && o@[(k0 + z) - lo] == (if ajob_truth(jg, cg, k0 + z, x) { 2u8 } else { 1u8 });
                        assert(m@[i2] == ajob_truth(jg, cg, i2, x));
                    }
                }
            }
            z = z + 1;
        }
        y = y + 1;
    }
    Some(m)
}

// ------------------------------------------------------------------------------------------- keys and values

pub proof fn lemma_num_align(a: int, se: nat, c: int, sv: nat, s: nat, emul: int, vmul: int)
    requires
        s == max_nat(se, sv),
        emul == pow10((s - se) as nat),
        vmul == pow10((s - sv) as nat),
    ensures
        num_cmp(a, se, c, sv) == sign(a * emul - c * vmul),
        num_cmp(c, sv, a, se) == sign(c * vmul - a * emul),
{
    assert(max_nat(sv, se) == s);
}

pub open spec fn fam_scale(f: TyFam) -> nat {
    match f {
        TyFam::Num(s) => s as nat,
        _ => 0,
    }
}

/// Threshold `t` (NULL: `tn`) stands for value `v` against keys of family `f` scaled by `emul`: comparing a key `a`'s
/// value with `v` is comparing `a * emul` with `t`.
pub open spec fn thr_ok(f: TyFam, emul: int, v: Val, t: int, tn: bool) -> bool {
    &&& tn == (v is Null)
    &&& !tn ==> forall|a: int, op: CmpOp| #![trigger cmp_truth(op, kval(f, a), v)]
            cmp_truth(op, kval(f, a), v) == Ok::<Truth, SqlError>(truth_of(key_cmp(op, a * emul, t)))
                && cmp_truth(op, v, kval(f, a)) == Ok::<Truth, SqlError>(truth_of(key_cmp(op, t, a * emul)))
}

/// The thresholds of the scalars `vals` for keys of family `f` (`None`: scalars of mixed kinds or scales, or out of
/// range): the thresholds, NULL marks and the keys' factor.
fn thresholds<'a>(vals: &Vec<SVal<'a>>, f: TyFam) -> (r: Option<(Vec<i128>, Vec<bool>, i128)>)
    ensures
        r matches Some((thr, tn, emul)) ==> thr@.len() == vals@.len() && tn@.len() == vals@.len() && 1 <= emul <= EMUL_MAX
            && forall|x: int| 0 <= x < vals@.len() ==> #[trigger] thr_ok(f, emul as int, vals@[x]@, thr@[x] as int, tn@[x]),
{
    let n = vals.len();
    // The kind of the non-NULL scalars: 1 integers, 2 dates, 3 numerics of scale `sv`.
    let mut kind: u8 = 0;
    let mut sv: u32 = 0;
    let mut x: usize = 0;
    while x < n
        invariant
            n == vals@.len(),
            x <= n,
            kind <= 3,
            forall|y: int| 0 <= y < x ==> match #[trigger] vals@[y] {
                SVal::Null => true,
                SVal::Int(_) => kind == 1,
                SVal::Date(_) => kind == 2,
                SVal::Num(_, s) => kind == 3 && s == sv,
                _ => false,
            },
        decreases n - x,
    {
        let (k2, s2): (u8, u32) = match vals[x] {
            SVal::Null => (kind, sv),
            SVal::Int(_) => (1, 0),
            SVal::Date(_) => (2, 0),
            SVal::Num(_, s) => (3, s),
            _ => { return None; },
        };
        if k2 != kind && kind != 0 {
            return None;
        }
        if k2 == 3 && kind == 3 && s2 != sv {
            return None;
        }
        let ghost kind0 = kind;
        let ghost sv0 = sv;
        if kind == 0 && k2 != 0 {
            kind = k2;
            sv = s2;
        }
        proof {
            assert forall|y: int| 0 <= y < x + 1 implies match #[trigger] vals@[y] {
                SVal::Null => true,
                SVal::Int(_) => kind == 1,
                SVal::Date(_) => kind == 2,
                SVal::Num(_, s) => kind == 3 && s == sv,
                _ => false,
            } by {
                if y < x {
                    if kind0 == 0 {
                        assert(vals@[y] is Null);
                    }
                }
            }
        }
        x = x + 1;
    }
    let fam_ok = match (f, kind) {
        (TyFam::Date, 2) => true,
        (TyFam::Date, 0) => true,
        (TyFam::Int, 1) => true,
        (TyFam::Int, 3) => true,
        (TyFam::Int, 0) => true,
        (TyFam::Num(_), 3) => true,
        (TyFam::Num(_), 1) => true,
        (TyFam::Num(_), 0) => true,
        _ => false,
    };
    if !fam_ok {
        return None;
    }
    let se: u32 = match f {
        TyFam::Num(s) => s,
        _ => 0,
    };
    let svv: u32 = if kind == 3 { sv } else { 0 };
    let s: u32 = if se >= svv { se } else { svv };
    let emul = pow10_small(s - se)?;
    let vmul = pow10_small(s - svv)?;
    if emul > EMUL_MAX {
        return None;
    }
    proof {
        crate::spec::numeric::lemma_pow10_positive((s - se) as nat);
        crate::spec::numeric::lemma_pow10_positive((s - svv) as nat);
    }
    let mut thr: Vec<i128> = Vec::with_capacity(n);
    let mut tn: Vec<bool> = Vec::with_capacity(n);
    let mut x: usize = 0;
    while x < n
        invariant
            n == vals@.len(),
            x <= n,
            thr@.len() == x,
            tn@.len() == x,
            kind <= 3,
            forall|y: int| 0 <= y < n ==> match #[trigger] vals@[y] {
                SVal::Null => true,
                SVal::Int(_) => kind == 1,
                SVal::Date(_) => kind == 2,
                SVal::Num(_, s) => kind == 3 && s == sv,
                _ => false,
            },
            fam_ok,
            se == fam_scale(f),
            svv == (if kind == 3 { sv } else { 0 }),
            s == max_nat(se as nat, svv as nat),
            emul as int == pow10((s - se) as nat),
            vmul as int == pow10((s - svv) as nat),
            1 <= emul <= EMUL_MAX,
            vmul >= 1,
            f is Date ==> kind == 2 || kind == 0,
            f is Int ==> kind == 1 || kind == 3 || kind == 0,
            f is Num ==> kind == 3 || kind == 1 || kind == 0,
            forall|y: int| 0 <= y < x ==> #[trigger] thr_ok(f, emul as int, vals@[y]@, thr@[y] as int, tn@[y]),
        decreases n - x,
    {
        let v = vals[x];
        let ghost tb = thr@;
        let ghost nb = tn@;
        match v {
            SVal::Null => {
                thr.push(0);
                tn.push(true);
            },
            SVal::Int(k) => {
                // integer scalar: scale 0 (`vmul` is 1 since `svv` is 0)
                let t = match (k as i128).checked_mul(vmul) {
                    Some(t) => t,
                    None => { return None; },
                };
                thr.push(t);
                tn.push(false);
                proof {
                    assert(kind == 1);
                    lemma_thr_num(f, emul as int, k as int, 0, s as nat, vmul as int, t as int);
                }
            },
            SVal::Num(c, sc) => {
                let t = match c.checked_mul(vmul) {
                    Some(t) => t,
                    None => { return None; },
                };
                thr.push(t);
                tn.push(false);
                proof {
                    assert(kind == 3 && sc == sv);
                    lemma_thr_num(f, emul as int, c as int, sc as nat, s as nat, vmul as int, t as int);
                }
            },
            SVal::Date(d) => {
                let t = (d as i128) + 10957;
                thr.push(t);
                tn.push(false);
                proof {
                    assert(kind == 2);
                    assert(f is Date);
                    lemma_thr_date(emul as int, d as int, t as int);
                }
            },
            _ => { return None; },
        }
        proof {
            assert forall|y: int| 0 <= y < x + 1 implies #[trigger] thr_ok(f, emul as int, vals@[y]@, thr@[y] as int, tn@[y]) by {
                if y < x {
                    assert(thr@[y] == tb[y] && tn@[y] == nb[y]);
                }
            }
        }
        x = x + 1;
    }
    Some((thr, tn, emul))
}

fn pow10_small(k: u32) -> (r: Option<i128>)
    ensures r matches Some(p) ==> p as int == pow10(k as nat) && p >= 1,
{
    if k > 30 {
        return None;
    }
    let p = crate::exec::numeric::pow10_exec(k)?;
    proof { crate::spec::numeric::lemma_pow10_positive(k as nat); }
    Some(p)
}

proof fn lemma_thr_num(f: TyFam, emul: int, c: int, sv: nat, s: nat, vmul: int, t: int)
    requires
        f is Int || f is Num,
        s == max_nat(fam_scale(f), sv),
        emul == pow10((s - fam_scale(f)) as nat),
        vmul == pow10((s - sv) as nat),
        t == c * vmul,
    ensures
        thr_ok(f, emul, Val::Num { coeff: c, scale: sv }, t, false),
        sv == 0 ==> thr_ok(f, emul, Val::Int(c), t, false),
{
    let se = fam_scale(f);
    assert forall|a: int, op: CmpOp| #![trigger cmp_truth(op, kval(f, a), Val::Num { coeff: c, scale: sv })]
        cmp_truth(op, kval(f, a), Val::Num { coeff: c, scale: sv }) == Ok::<Truth, SqlError>(truth_of(key_cmp(op, a * emul, t)))
            && cmp_truth(op, Val::Num { coeff: c, scale: sv }, kval(f, a)) == Ok::<Truth, SqlError>(truth_of(key_cmp(op, t, a * emul))) by {
        lemma_num_align(a, se, c, sv, s, emul, vmul);
    }
    if sv == 0 {
        assert forall|a: int, op: CmpOp| #![trigger cmp_truth(op, kval(f, a), Val::Int(c))]
            cmp_truth(op, kval(f, a), Val::Int(c)) == Ok::<Truth, SqlError>(truth_of(key_cmp(op, a * emul, t)))
                && cmp_truth(op, Val::Int(c), kval(f, a)) == Ok::<Truth, SqlError>(truth_of(key_cmp(op, t, a * emul))) by {
            lemma_num_align(a, se, c, 0, s, emul, vmul);
            match f {
                TyFam::Int => {
                    assert(s == 0);
                    assert(pow10(0) == 1);
                    assert(emul == 1 && vmul == 1);
                },
                _ => {},
            }
        }
    }
}

proof fn lemma_thr_date(emul: int, d: int, t: int)
    requires emul == 1, t == d + 10957,
    ensures thr_ok(TyFam::Date, emul, Val::Date(d), t, false),
{
    assert forall|a: int, op: CmpOp| #![trigger cmp_truth(op, kval(TyFam::Date, a), Val::Date(d))]
        cmp_truth(op, kval(TyFam::Date, a), Val::Date(d)) == Ok::<Truth, SqlError>(truth_of(key_cmp(op, a * emul, t)))
            && cmp_truth(op, Val::Date(d), kval(TyFam::Date, a)) == Ok::<Truth, SqlError>(truth_of(key_cmp(op, t, a * emul))) by {
        assert((a - 10957) - d == a * emul - t);
        assert(d - (a - 10957) == t - a * emul);
    }
}

// ------------------------------------------------------------------------------------------- the job of a conjunct

/// On every tuple of the list and entry of its outer key row, the job's comparison is the conjunct's truth.
pub open spec fn ajob_answers<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, job: AggJob, cols: Seq<Vec<u32>>, p: Pred) -> bool {
    forall|i: int, x: int| 0 <= i < rs.n && 0 <= x < job.ids@.len() && job.ids@[x] == cols[job.kslot as int]@[i]
        ==> #[trigger] ajob_truth(job, cols, i, x) == conj_true(db, env, src_tuple(rs, i), p)
}

fn pos_fam<'a, 'b>(env: &Env<'a, 'b>, o: usize, Ghost(db): Ghost<Database>) -> (r: Option<TyFam>)
    requires env_ok(env, db),
{
    let k = input_of(env, o, Ghost(db))?;
    let c = env.ctx.len();
    let col = env.posmap[o - c].1;
    let t = match &env.inputs[k] {
        Input::Base(t) => *t,
        Input::Mat(_) => { return None; },
    };
    proof {
        assert(inputs_wf(db, env.inputs@));
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(posmap_ok(env.posmap@, env.inputs@));
        assert(col < input_width(&env.inputs@[k as int]));
    }
    let tc = ty_col(env.tabs, t, col, Ghost(db))?;
    Some(tc.fam)
}

fn copy_ids(v: &Vec<u32>) -> (r: Vec<u32>)
    ensures r@ == v@,
{
    let mut r: Vec<u32> = Vec::with_capacity(v.len());
    r.extend_from_slice(v.as_slice());
    proof {
        assert forall|j: int| 0 <= j < v@.len() implies #[trigger] r@[j] == v@[j] by {
            assert(vstd::pervasive::cloned::<u32>(v@[j], r@[j]));
        }
        assert(r@ =~= v@);
    }
    r
}

/// The shape of `e`: column `o` (`castk` 0, value family `vf == f`), or the integer column cast to numeric (1, `vf`
/// numeric of scale 0) or to int8 (2, `vf` integer).
pub open spec fn e_shape(e: Expr, o: nat, castk: u8, f: TyFam, vf: TyFam) -> bool {
    &&& castk == 0 ==> e == Expr::Col(o) && vf == f
    &&& castk == 1 ==> e == Expr::Cast { cast: CastOp::IntToNumeric, arg: Box::new(Expr::Col(o)) } && f == TyFam::Int && vf == TyFam::Num(0)
    &&& castk == 2 ==> e == Expr::Cast { cast: CastOp::Int4ToInt8, arg: Box::new(Expr::Col(o)) } && f == TyFam::Int && vf == TyFam::Int
    &&& castk <= 2
}

/// The column `o` that `e` reads and how (`castk`, see `e_shape`).
fn e_form(e: &EExpr) -> (r: Option<(usize, u8)>)
    ensures
        r matches Some((o, k)) ==> k <= 2
            && (k == 0 ==> view_expr(*e) == Expr::Col(o as nat))
            && (k == 1 ==> view_expr(*e) == Expr::Cast { cast: CastOp::IntToNumeric, arg: Box::new(Expr::Col(o as nat)) })
            && (k == 2 ==> view_expr(*e) == Expr::Cast { cast: CastOp::Int4ToInt8, arg: Box::new(Expr::Col(o as nat)) }),
{
    match e {
        EExpr::Col(o) => Some((*o, 0)),
        EExpr::Cast { cast, arg } => {
            let k: u8 = match cast {
                CastOp::IntToNumeric => 1,
                CastOp::Int4ToInt8 => 2,
                _ => { return None; },
            };
            match &**arg {
                EExpr::Col(o) => {
                    proof {
                        assert(view_expr(**arg) == Expr::Col(*o as nat));
                    }
                    Some((*o, k))
                },
                _ => None,
            }
        },
        _ => None,
    }
}

proof fn lemma_e_val(db: Database, row: Row, e: Expr, o: nat, castk: u8, f: TyFam, vf: TyFam, a: int)
    requires
        o < row.len(),
        row[o as int] == kval(f, a),
        e_shape(e, o, castk, f, vf),
    ensures
        eval_expr(db, row, e) == Ok::<Val, SqlError>(kval(vf, a)),
{
    assert(eval_expr(db, row, Expr::Col(o)) == Ok::<Val, SqlError>(kval(f, a)));
}

#[verifier::spinoff_prover]
proof fn lemma_ajob_tuple<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, job: AggJob, cols: Seq<Vec<u32>>, p: Pred,
    e: EExpr, o: usize, castk: u8, vf: TyFam, la: IxAggPlan<'a>, pr: AggPre<'a>, i: int, x: int)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        all_full(db, env.inputs@, rs),
        0 <= i < rs.n,
        0 <= x < job.ids@.len(),
        job.kslot == 0,
        cols.len() >= 1,
        job.ids@[x] == cols[0]@[i],
        pr.k < rs.ids@.len(),
        cols[0]@ == rs.ids@[pr.k as int]@,
        job.ids@ == pr.ids@,
        x < pr.vals@.len(),
        agg_pre_ok(db, env, la, pr),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] ixagg_ok(db, env_row(db, env, tup), p, job.op, e, job.flip, la),
        e_shape(view_expr(e), o as nat, castk, job.efam, vf),
        forall|i2: int| 0 <= i2 < rs.n ==> o < env_row(db, env, #[trigger] src_tuple(rs, i2)).len()
            && env_row(db, env, src_tuple(rs, i2))[o as int] == osrc_val(job.esrc, job.efam, cols, i2),
        osrc_wf(job.esrc, job.efam, cols, rs.n as nat),
        job.esrc is Col,
        thr_ok(vf, job.emul as int, pr.vals@[x]@, job.thr@[x] as int, job.tnull@[x]),
    ensures
        ajob_truth(job, cols, i, x) == conj_true(db, env, src_tuple(rs, i), p),
{
    let t = src_tuple(rs, i);
    let row = env_row(db, env, t);
    let f = job.efam;
    assert(full_tuple(db, env.inputs@, t));
    assert(t[pr.k as int] == rs.ids@[pr.k as int]@[i]);
    assert(t[pr.k as int] == pr.ids@[x]);
    assert(pr.k < t.len());
    assert(ixagg_scalar(db, la, row) == Ok::<Val, SqlError>(pr.vals@[x]@));
    assert(ixagg_ok(db, row, p, job.op, e, job.flip, la));
    assert(row[o as int] == osrc_val(job.esrc, f, cols, i));
    lemma_osrc_val(job.esrc, f, cols, i, rs.n as nat);
    let a = ekey(job, cols, i);
    lemma_e_val(db, row, view_expr(e), o as nat, castk, f, vf, a);
    assert(eval_pred(db, row, p) == cmp3(job.op, kval(vf, a), pr.vals@[x]@, job.flip));
    if !job.tnull@[x] {
        assert(cmp_truth(job.op, kval(vf, a), pr.vals@[x]@) == Ok::<Truth, SqlError>(truth_of(key_cmp(job.op, a * job.emul, job.thr@[x] as int))));
    }
}

/// The batch job of conjunct `j` over the tuple list (`None`: not a comparison with precomputed scalars of a typed
/// column, or scalars without a common typed form), with its id columns.
pub fn agg_job<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, j: usize, rs: &RowSet,
    Ghost(db): Ghost<Database>) -> (r: Option<(AggJob, Vec<Vec<u32>>)>)
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        j < conjs@.len(),
        rowset_wf(db, env.inputs@, rs),
        all_full(db, env.inputs@, rs),
    ensures
        r matches Some((job, cols)) ==> ajob_wf(job, cols@, rs.n as nat)
            && ajob_answers(db, env, rs, job, cols@, view_pred(*conjs@[j as int])),
{
    proof {
        assert(sub_entry_ok(db, env, view_pred(*conjs@[j as int]), subs.entries@[j as int]));
    }
    let (op, e, flip, la, pr) = match &subs.entries[j] {
        SubEntry::IxAgg { op, e, flip, la, pre: Some(pr) } => (*op, *e, *flip, la, pr),
        _ => { return None; },
    };
    let (o, castk) = e_form(e)?;
    let f = pos_fam(env, o, Ghost(db))?;
    let is_int = match f {
        TyFam::Int => true,
        _ => false,
    };
    if castk != 0 && !is_int {
        return None;
    }
    let vf = if castk == 1 { TyFam::Num(0) } else { f };
    proof {
        assert(e_shape(view_expr(*e), o as nat, castk, f, vf));
    }
    let ke = input_of(env, o, Ghost(db))?;
    if pr.k >= rs.ids.len() {
        return None;
    }
    let mut need: Vec<usize> = Vec::new();
    need.push(pr.k);
    if ke != pr.k {
        need.push(ke);
    }
    proof { assert(need@[0] == pr.k); }
    let cols = copy_cols(rs, &need)?;
    proof {
        assert(need@[0] < rs.ids@.len() && cols@[0]@ == rs.ids@[need@[0] as int]@);
    }
    let esrc = osrc_of(env, rs, o, f, &cols, &need, Ghost(db))?;
    let ok64 = match esrc {
        OSrc::Col { slot, col } => match col.data {
            TyData::W128(_) => false,
            _ => true,
        },
        _ => false,
    };
    if !ok64 {
        return None;
    }
    let (thr, tnull, emul) = thresholds(&pr.vals, vf)?;
    let ids = copy_ids(&pr.ids);
    let job = AggJob { kslot: 0, ids, thr, tnull, esrc, efam: f, emul, op, flip };
    proof {
        let p = view_pred(*conjs@[j as int]);
        assert(cols@[0]@ == rs.ids@[pr.k as int]@);
        assert(agg_pre_ok(db, env, *la, *pr));
        assert forall|i: int, x: int| 0 <= i < rs.n && 0 <= x < job.ids@.len() && job.ids@[x] == cols@[job.kslot as int]@[i]
            implies #[trigger] ajob_truth(job, cols@, i, x) == conj_true(db, env, src_tuple(rs, i), p) by {
            assert(thr_ok(vf, emul as int, pr.vals@[x]@, job.thr@[x] as int, job.tnull@[x]));
            lemma_ajob_tuple(db, env, rs, job, cols@, p, *e, o, castk, vf, *la, *pr, i, x);
        }
    }
    Some((job, cols))
}

// ------------------------------------------------------------------------------------------- a batch phase

pub open spec fn marked_true<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, l: Seq<usize>, pl: Seq<bool>, t: Seq<u32>) -> bool {
    forall|x: int| 0 <= x < pl.len() && #[trigger] pl[x] ==> conj_true(db, env, t, pv[l[x] as int])
}

pub proof fn lemma_mark<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, l: Seq<usize>, pl: Seq<bool>, x: int, t: Seq<u32>)
    requires 0 <= x < pl.len(),
    ensures
        marked_true(db, env, pv, l, pl.update(x, true), t)
            == (marked_true(db, env, pv, l, pl, t) && conj_true(db, env, t, pv[l[x] as int])),
{
    let pl2 = pl.update(x, true);
    if marked_true(db, env, pv, l, pl2, t) {
        assert(pl2[x]);
        assert forall|x2: int| 0 <= x2 < pl.len() && #[trigger] pl[x2] implies conj_true(db, env, t, pv[l[x2] as int]) by {
            assert(pl2[x2]);
        }
    }
    if marked_true(db, env, pv, l, pl, t) && conj_true(db, env, t, pv[l[x] as int]) {
        assert forall|x2: int| 0 <= x2 < pl2.len() && #[trigger] pl2[x2] implies conj_true(db, env, t, pv[l[x2] as int]) by {
            if x2 != x { assert(pl[x2]); }
        }
    }
}

/// Answers the comparisons with precomputed scalars among the unmarked conjuncts `l[x]` on worker tasks, folding
/// them into the marks `pl` and the per-tuple answers `pm` (`pm[q]`: every marked conjunct is `True` on tuple `q`).
pub fn agg_phase<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, rs: &RowSet, l: &Vec<usize>,
    pm: Vec<bool>, pl: Vec<bool>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: (Vec<bool>, Vec<bool>))
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        rowset_wf(db, env.inputs@, rs),
        all_full(db, env.inputs@, rs),
        1 <= workers <= MAX_WORKERS,
        pm@.len() == rs.n,
        pl@.len() == l@.len(),
        forall|x: int| 0 <= x < l@.len() ==> (#[trigger] l@[x]) < conjs@.len(),
        forall|q: int| 0 <= q < rs.n ==> #[trigger] pm@[q] == marked_true(db, env, conj_views(conjs@), l@, pl@, src_tuple(rs, q)),
    ensures
        r.0@.len() == rs.n,
        r.1@.len() == l@.len(),
        forall|x: int| 0 <= x < l@.len() && #[trigger] pl@[x] ==> r.1@[x],
        forall|q: int| 0 <= q < rs.n ==> #[trigger] r.0@[q] == marked_true(db, env, conj_views(conjs@), l@, r.1@, src_tuple(rs, q)),
{
    let ghost pv = conj_views(conjs@);
    let ghost pl0 = pl@;
    let mut pm = pm;
    let mut pl = pl;
    let n = rs.n;
    let nl = l.len();
    let mut x: usize = 0;
    while x < nl
        invariant
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            rowset_wf(db, env.inputs@, rs),
            all_full(db, env.inputs@, rs),
            1 <= workers <= MAX_WORKERS,
            pv == conj_views(conjs@),
            n == rs.n,
            nl == l@.len(),
            x <= nl,
            pm@.len() == n,
            pl@.len() == nl,
            pl0.len() == nl,
            forall|x2: int| 0 <= x2 < nl ==> (#[trigger] l@[x2]) < conjs@.len(),
            forall|x2: int| 0 <= x2 < nl && #[trigger] pl0[x2] ==> pl@[x2],
            forall|q: int| 0 <= q < n ==> #[trigger] pm@[q] == marked_true(db, env, pv, l@, pl@, src_tuple(rs, q)),
        decreases nl - x,
    {
        if !pl[x] {
            let j = l[x];
            match agg_job(env, conjs, subs, j, rs, Ghost(db)) {
                Some((job, cols)) => {
                    let ghost jg = job;
                    let ghost cg = cols@;
                    match run_ajob(job, cols, n, workers, dispatch) {
                        Some(m) => {
                            let ghost pm0 = pm@;
                            let ghost plb = pl@;
                            let mut q: usize = 0;
                            while q < n
                                invariant
                                    n == rs.n,
                                    m@.len() == n,
                                    pm@.len() == n,
                                    q <= n,
                                    forall|q2: int| 0 <= q2 < q ==> #[trigger] pm@[q2] == (pm0[q2] && m@[q2]),
                                    forall|q2: int| q <= q2 < n ==> #[trigger] pm@[q2] == pm0[q2],
                                decreases n - q,
                            {
                                let v = pm[q] && m[q];
                                pm.set(q, v);
                                q = q + 1;
                            }
                            pl.set(x, true);
                            proof {
                                assert forall|q2: int| 0 <= q2 < n implies #[trigger] pm@[q2]
                                    == marked_true(db, env, pv, l@, pl@, src_tuple(rs, q2)) by {
                                    let t = src_tuple(rs, q2);
                                    assert(ajob_res(jg, cg, q2, m@[q2]));
                                    let x2 = choose|x2: int| 0 <= x2 < jg.ids@.len() && jg.ids@[x2] == cg[jg.kslot as int]@[q2]
                                        && m@[q2] == ajob_truth(jg, cg, q2, x2);
                                    assert(ajob_truth(jg, cg, q2, x2) == conj_true(db, env, t, pv[j as int]));
                                    lemma_mark(db, env, pv, l@, plb, x as int, t);
                                    assert(pl@ == plb.update(x as int, true));
                                }
                            }
                        },
                        None => {},
                    }
                },
                None => {},
            }
        }
        x = x + 1;
    }
    (pm, pl)
}

pub fn any_true(pl: &Vec<bool>) -> (r: bool)
{
    let n = pl.len();
    let mut x: usize = 0;
    while x < n
        invariant n == pl@.len(), x <= n,
        decreases n - x,
    {
        if pl[x] {
            return true;
        }
        x = x + 1;
    }
    false
}

pub fn has_pre_agg<'a>(subs: &Subs<'a>, l: &Vec<usize>) -> (r: bool)
{
    let n = l.len();
    let mut x: usize = 0;
    while x < n
        invariant n == l@.len(), x <= n,
        decreases n - x,
    {
        let j = l[x];
        if j < subs.entries.len() {
            match &subs.entries[j] {
                SubEntry::IxAgg { pre: Some(_), .. } => { return true; },
                _ => {},
            }
        }
        x = x + 1;
    }
    false
}

} // verus!
