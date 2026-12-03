//! Rows of a few keys in a long key column, each key held by a row whose `sizes` value is `v`: first the guess
//! `k - col[0]` for every key (exact when the keys are `col[0] + row`); when a guess misses, one parallel pass over
//! the rows with `sizes` value `v` probes a `KeyIndex` of the wanted keys (a function of the key: the last wanted
//! position with that key collects the row). The size test comes first: it is a sequential read, and only the rows
//! that pass it read their key and probe the set.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::common::key_index::KeyIndex;
use crate::agent::common::key_set::KeySet;

verus! {

/// Some row of `col` holds `k`.
pub open spec fn occurs(col: Seq<i64>, k: i64) -> bool {
    exists|a: int| 0 <= a < col.len() && #[trigger] col[a] == k
}

/// Some row of `col` with `sizes` value `v` holds `k`.
pub open spec fn occurs_at(col: Seq<i64>, sizes: Seq<i64>, v: i64, k: i64) -> bool {
    exists|a: int| 0 <= a < col.len() && #[trigger] col[a] == k && sizes[a] == v
}

/// Position `j` is the last one of `want` with its key.
pub open spec fn last_of(want: Seq<i64>, j: int) -> bool {
    forall|j2: int| j < j2 < want.len() ==> want[j2] != want[j]
}

/// One task of the pass: the rows of `[lo, hi)` whose key is wanted (it allocates its output).
pub struct FindTask {
    pub col: &'static [i64],
    pub sizes: &'static [i64],
    pub v: i64,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub want: Arc<Vec<i64>>,
    pub ix: Arc<KeyIndex>,
    pub set: Arc<KeySet>,
}

/// `out[j]` is `n` or a row of `[lo, hi)` holding `want[j]`; every row of `[lo, hi)` holding a wanted key is
/// recorded at the last position of that key or that position already holds a row.
pub open spec fn found_ok(col: Seq<i64>, sizes: Seq<i64>, v: i64, n: int, want: Seq<i64>, lo: int, hi: int, out: Seq<usize>) -> bool {
    &&& out.len() == want.len()
    &&& forall|j: int| 0 <= j < out.len() && #[trigger] out[j] != n ==> out[j] < n && col[out[j] as int] == want[j]
    &&& forall|j: int, a: int| 0 <= j < out.len() && lo <= a < hi && last_of(want, j) && #[trigger] col[a] == #[trigger] want[j]
        && sizes[a] == v ==> out[j] != n
}

impl WorkerTask for FindTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool {
        &&& self.col@.len() == self.n
        &&& self.sizes@.len() == self.n
        &&& self.lo <= self.hi <= self.n
        &&& self.ix.wf(self.want@)
        &&& self.set.wf() && self.set.keys() == self.want@
    }

    open spec fn post(&self, r: Vec<usize>) -> bool {
        found_ok(self.col@, self.sizes@, self.v, self.n as int, self.want@, self.lo as int, self.hi as int, r@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (r: Vec<usize>) {
        let FindTask { col, sizes, v, n, lo, hi, want, ix, set } = self;
        let w: &Vec<i64> = &*want;
        // `n` (no row) for every wanted key.
        let mut out = vec![n; w.len()];
        proof {
            assert forall|j: int| 0 <= j < out@.len() implies #[trigger] out@[j] == n by {
                assert(cloned(n, out@[j]));
            }
        }
        let ixr: &KeyIndex = &*ix;
        let st: &KeySet = &*set;
        let mut a = lo;
        while a < hi
            invariant
                col@.len() == n, sizes@.len() == n, lo <= a <= hi <= n,
                ixr.wf(w@),
                st.wf() && st.keys() == w@,
                found_ok(col@, sizes@, v, n as int, w@, lo as int, a as int, out@),
            decreases hi - a,
        {
            let k = col[a];
            // Most rows fail the size test or the set's filter without touching the index.
            let m = if sizes[a] == v && st.contains(k) { ixr.find_vec(w, k) } else { None };
            match m {
                Some(j) => {
                    let ghost o0 = out@;
                    out[j] = a;
                    proof {
                        assert forall|j1: int, a1: int| 0 <= j1 < out@.len() && lo <= a1 < a + 1 && last_of(w@, j1)
                            && #[trigger] col@[a1] == #[trigger] w@[j1] && sizes@[a1] == v implies out@[j1] != n by {
                            if a1 < a && j1 != j as int {
                                assert(o0[j1] != n);
                            } else if a1 == a && j1 != j as int {
                                // `j` is the last position with key `k`, and so is `j1`.
                                if j1 < j as int {
                                    assert(w@[j as int] == w@[j1]);
                                } else {
                                    assert(w@[j1] == k);
                                }
                            }
                        }
                        assert forall|j1: int| 0 <= j1 < out@.len() && #[trigger] out@[j1] != n
                            implies out@[j1] < n && col@[out@[j1] as int] == w@[j1] by {
                            if j1 != j as int { assert(out@[j1] == o0[j1]); }
                        }
                    }
                },
                None => {},
            }
            a = a + 1;
        }
        out
    }
}

/// The row of each wanted key (every one occurs in the column; `n` is its length).
pub fn find_rows(col: &'static [i64], sizes: &'static [i64], v: i64, n: usize, want: Vec<i64>, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<Vec<usize>, WorkerFailure>)
    requires
        col@.len() == n,
        sizes@.len() == n,
        1 <= workers <= MAX_WORKERS,
        forall|j: int| 0 <= j < want@.len() ==> occurs_at(col@, sizes@, v, #[trigger] want@[j]),
    ensures
        r matches Ok(rows) ==> rows@.len() == want@.len()
            && forall|j: int| 0 <= j < want@.len() ==> #[trigger] rows@[j] < n && col@[rows@[j] as int] == want@[j],
{
    let m = want.len();
    let mut rows: Vec<usize> = Vec::with_capacity(m);
    let mut all = true;
    let mut j: usize = 0;
    while j < m
        invariant
            col@.len() == n, m == want@.len(),
            j <= m, rows@.len() == j,
            forall|x: int| 0 <= x < m ==> occurs_at(col@, sizes@, v, #[trigger] want@[x]),
            forall|x: int| 0 <= x < j ==> #[trigger] rows@[x] < n,
            all ==> forall|x: int| 0 <= x < j ==> col@[#[trigger] rows@[x] as int] == want@[x],
        decreases m - j,
    {
        let k = want[j];
        let mut r = 0usize;
        if n > 0 {
            let g: i128 = k as i128 - col[0] as i128;
            if 0 <= g && g < n as i128 && col[g as usize] == k {
                r = g as usize;
            } else {
                all = false;
            }
        } else {
            all = false;
        }
        if n == 0 {
            proof { assert(occurs_at(col@, sizes@, v, want@[j as int])); }
        }
        rows.push(r);
        j = j + 1;
    }
    if all {
        return Ok(rows);
    }
    let ix = match KeyIndex::new(want.as_slice(), m) {
        Some(ix) => ix,
        None => {
            // Not reachable for at most 2^32 - 2 wanted keys; scan per key.
            let mut rows: Vec<usize> = Vec::with_capacity(m);
            let mut j: usize = 0;
            while j < m
                invariant
                    col@.len() == n, m == want@.len(),
                    j <= m, rows@.len() == j,
                    forall|x: int| 0 <= x < m ==> occurs_at(col@, sizes@, v, #[trigger] want@[x]),
                    forall|x: int| 0 <= x < j ==> #[trigger] rows@[x] < n && col@[rows@[x] as int] == want@[x],
                decreases m - j,
            {
                let r = match crate::agent::common::key_lookup::find_key(col, n, want[j]) {
                    Some(r) => r,
                    None => {
                        proof {
                            assert(occurs_at(col@, sizes@, v, want@[j as int]));
                            let a = choose|a: int| 0 <= a < n && #[trigger] col@[a] == want@[j as int] && sizes@[a] == v;
                        }
                        vstd::pervasive::unreached()
                    },
                };
                rows.push(r);
                j = j + 1;
            }
            return Ok(rows);
        },
    };
    let set = KeySet::new(want.clone());
    let want_arc = Arc::new(want);
    let ix_arc = Arc::new(ix);
    let set_arc = Arc::new(set);
    let nt = workers;
    let chunk = if n / nt == 0 { 1 } else { n / nt };
    let mut tasks: Vec<FindTask> = Vec::new();
    let mut lo: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant
            col@.len() == n, sizes@.len() == n,
            1 <= nt <= MAX_WORKERS,
            t <= nt, lo <= n,
            tasks@.len() == t,
            ix_arc.wf(want_arc@),
            set_arc.wf() && set_arc.keys() == want_arc@,
            m == want_arc@.len(),
            forall|i: int| 0 <= i < t ==> {
                let tk = #[trigger] tasks@[i];
                &&& tk.pre() && tk.col == col && tk.sizes == sizes && tk.v == v && tk.n == n && tk.want == want_arc
                &&& (i == 0 ==> tk.lo == 0)
                &&& (i > 0 ==> tk.lo == tasks@[i - 1].hi)
            },
            t > 0 ==> tasks@[t - 1].hi == lo,
            t == 0 ==> lo == 0,
            t == nt ==> lo == n,
        decreases nt - t,
    {
        let hi = if t + 1 == nt { n } else if n - lo > chunk { lo + chunk } else { n };
        let task = FindTask { col, sizes, v, n, lo, hi, want: want_arc.clone(), ix: ix_arc.clone(), set: set_arc.clone() };
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            assert forall|i: int| 0 <= i < t + 1 implies {
                let tk = #[trigger] tasks@[i];
                &&& tk.pre() && tk.col == col && tk.sizes == sizes && tk.v == v && tk.n == n && tk.want == want_arc
                &&& (i == 0 ==> tk.lo == 0)
                &&& (i > 0 ==> tk.lo == tasks@[i - 1].hi)
            } by {
                if i < t { assert(tasks@[i] == t0[i]); if i > 0 { assert(tasks@[i - 1] == t0[i - 1]); } }
            }
        }
        lo = hi;
        t = t + 1;
    }
    let ghost tg = tasks@;
    let outs = if nt == 1 {
        let mut tasks = tasks;
        let only = tasks.pop().unwrap();
        let o = only.run();
        let mut outs: Vec<Vec<usize>> = Vec::new();
        outs.push(o);
        outs
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(e) => return Err(e),
        }
    };
    proof {
        if nt == 1 { assert(tg[0].post(outs@[0])); }
    }
    // Merge: res[j] is n or a row holding want[j]; a last position j is n only if no row of the covered prefix
    // holds its key.
    let w: &Vec<i64> = &*want_arc;
    let mut res: Vec<usize> = vec![n; m];
    proof {
        assert forall|j: int| 0 <= j < res@.len() implies #[trigger] res@[j] == n by {
            assert(cloned(n, res@[j]));
        }
    }
    let mut ti: usize = 0;
    while ti < nt
        invariant
            col@.len() == n, sizes@.len() == n, m == w@.len(), *w == *want_arc,
            outs@.len() == nt, tg.len() == nt, 1 <= nt,
            ti <= nt,
            forall|i: int| 0 <= i < nt ==> #[trigger] tg[i].post(outs@[i]),
            forall|i: int| 0 <= i < nt ==> {
                let tk = #[trigger] tg[i];
                &&& tk.col == col && tk.sizes == sizes && tk.v == v && tk.n == n && tk.want == want_arc
                &&& (i == 0 ==> tk.lo == 0)
                &&& (i > 0 ==> tk.lo == tg[i - 1].hi)
            },
            tg[nt - 1].hi == n,
            found_ok(col@, sizes@, v, n as int, w@, 0, if ti == 0 { 0 } else { tg[ti - 1].hi as int }, res@),
        decreases nt - ti,
    {
        let o = &outs[ti];
        let ghost tk = tg[ti as int];
        let ghost cov = if ti == 0 { 0int } else { tg[ti - 1].hi as int };
        proof {
            assert(tk.post(outs@[ti as int]));
            assert(tk.lo as int == cov);
        }
        let mut j: usize = 0;
        while j < m
            invariant
                col@.len() == n, sizes@.len() == n, m == w@.len(), *w == *want_arc,
                ti < nt, outs@.len() == nt,
                *o == outs@[ti as int],
                tk == tg[ti as int],
                tk.col == col && tk.sizes == sizes && tk.v == v && tk.n == n && tk.want == want_arc,
                found_ok(col@, sizes@, v, n as int, w@, tk.lo as int, tk.hi as int, o@),
                res@.len() == m,
                j <= m,
                forall|x: int| 0 <= x < m && #[trigger] res@[x] != n ==> res@[x] < n && col@[res@[x] as int] == w@[x],
                forall|x: int, a: int| 0 <= x < m && 0 <= a < tk.lo && last_of(w@, x) && #[trigger] col@[a] == #[trigger] w@[x]
                    && sizes@[a] == v ==> res@[x] != n,
                forall|x: int, a: int| 0 <= x < j && tk.lo <= a < tk.hi && last_of(w@, x) && #[trigger] col@[a] == #[trigger] w@[x]
                    && sizes@[a] == v ==> res@[x] != n,
            decreases m - j,
        {
            let r = o[j];
            if r != n {
                res.set(j, r);
            }
            j = j + 1;
        }
        ti = ti + 1;
    }
    // Every wanted key's last position holds its row.
    let mut rows: Vec<usize> = Vec::with_capacity(m);
    let mut j: usize = 0;
    while j < m
        invariant
            col@.len() == n, sizes@.len() == n, m == w@.len(), *w == *want_arc,
            ix_arc.wf(w@),
            res@.len() == m,
            forall|x: int| 0 <= x < m ==> occurs_at(col@, sizes@, v, #[trigger] w@[x]),
            found_ok(col@, sizes@, v, n as int, w@, 0, n as int, res@),
            j <= m, rows@.len() == j,
            forall|x: int| 0 <= x < j ==> #[trigger] rows@[x] < n && col@[rows@[x] as int] == w@[x],
        decreases m - j,
    {
        let jl = match ix_arc.find_vec(w, w[j]) {
            Some(jl) => jl,
            None => { proof { assert(w@[j as int] == w@[j as int]); } vstd::pervasive::unreached() },
        };
        proof {
            assert(occurs_at(col@, sizes@, v, w@[j as int]));
            let a = choose|a: int| 0 <= a < n && #[trigger] col@[a] == w@[j as int] && sizes@[a] == v;
            assert(last_of(w@, jl as int));
            assert(col@[a] == w@[jl as int]);
        }
        let r = res[jl];
        rows.push(r);
        j = j + 1;
    }
    Ok(rows)
}

} // verus!
