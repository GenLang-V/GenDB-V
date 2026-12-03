//! Static totality of a block's conjuncts: the value classes of its environment rows (outer context values,
//! base-table column classes, classes computed from a materialized input's values) and the toolkit's class
//! analysis (`engine_link::classes`), so that a conjunct proved total never errs on any tuple and the block may
//! skip it on tuples it never forms.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::typing::db_wf;
use crate::spec::datetime::date_valid;
use crate::schema::schema_spec;
use crate::exec::value::*;
use crate::exec::ast::*;
use crate::exec::relational::schema::{view_schema, view_table_schema, ETableSchema};
use crate::flat_tables::TABLE_COUNT;
use crate::gendb_entry::schema_exec::schema_exec;
use crate::engine_link::classes::*;
use crate::engine_link::classes_values::{lemma_const_class, lemma_table_rows_in, lemma_row_in_concat};
use crate::engine_link::classes_sound::lemma_pred_total;
use crate::engine_link::classes_exec::pred_total_exec;
use crate::engine_link::classes_exec_ops::{const_class_exec, table_classes_exec, abs_i128};
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::planning::subquery_conjunct_plans::{SubEntry, Subs, entry_total, subs_ok};

verus! {

pub open spec fn col_in<'a>(col: Seq<SVal<'a>>, n: int, cl: VClass) -> bool {
    forall|i: int| 0 <= i < n ==> in_class(#[trigger] col[i]@, cl)
}

fn kind_of<'a>(v: SVal<'a>) -> (r: Option<VKind>)
    requires sval_ok(v), !(v is Null),
    ensures r matches Some(k) ==> in_class(v@, VClass { kind: k, nullable: false }),
{
    match v {
        SVal::Null => None,
        SVal::Bool(_) => Some(VKind::Bool),
        SVal::Int(x) => {
            let m = if x >= 0 { x as u128 } else { (-(x as i128)) as u128 };
            Some(VKind::Int { mag: m })
        },
        SVal::Num(_, s) => Some(VKind::Num { scale: s, digits: None }),
        SVal::Date(d) => if crate::exec::datetime::date_valid_exec(d as i64) { Some(VKind::Date) } else { None },
        SVal::Ts(_) => Some(VKind::Ts),
        SVal::Text(_) => Some(VKind::Text),
    }
}

/// Join two kinds of one column: the same kind (integers with the larger magnitude bound), or `None`.
fn kind_join(a: VKind, b: VKind) -> (r: Option<VKind>)
    ensures
        r matches Some(k) ==> forall|v: Val| (in_class(v, VClass { kind: a, nullable: false })
            || in_class(v, VClass { kind: b, nullable: false })) ==> in_class(v, VClass { kind: k, nullable: false }),
{
    match (a, b) {
        (VKind::NoValue, _) => Some(b),
        (_, VKind::NoValue) => Some(a),
        (VKind::Bool, VKind::Bool) => Some(VKind::Bool),
        (VKind::Int { mag: m1 }, VKind::Int { mag: m2 }) => Some(VKind::Int { mag: if m1 >= m2 { m1 } else { m2 } }),
        (VKind::Num { scale: s1, digits: None }, VKind::Num { scale: s2, digits: None }) =>
            if s1 == s2 { Some(VKind::Num { scale: s1, digits: None }) } else { None },
        (VKind::Date, VKind::Date) => Some(VKind::Date),
        (VKind::Ts, VKind::Ts) => Some(VKind::Ts),
        (VKind::Text, VKind::Text) => Some(VKind::Text),
        _ => None,
    }
}

pub fn col_class<'a>(col: &Vec<SVal<'a>>, n: usize) -> (r: Option<VClass>)
    requires
        n <= col@.len(),
        forall|i: int| 0 <= i < n ==> sval_ok(#[trigger] col@[i]),
    ensures
        r matches Some(cl) ==> col_in(col@, n as int, cl),
{
    let mut kind = VKind::NoValue;
    let mut nullable = false;
    let mut i: usize = 0;
    while i < n
        invariant
            n <= col@.len(),
            i <= n,
            forall|j: int| 0 <= j < n ==> sval_ok(#[trigger] col@[j]),
            forall|j: int| 0 <= j < i ==> in_class(#[trigger] col@[j]@, VClass { kind, nullable }),
        decreases n - i,
    {
        let v = col[i];
        match v {
            SVal::Null => {
                nullable = true;
            },
            _ => {
                let k = kind_of(v)?;
                let j = kind_join(kind, k)?;
                proof {
                    assert forall|x: int| 0 <= x < i implies in_class(#[trigger] col@[x]@, VClass { kind: j, nullable }) by {
                        if !(col@[x]@ is Null) {
                            assert(in_class(col@[x]@, VClass { kind, nullable: false }));
                        }
                    }
                }
                kind = j;
            },
        }
        proof {
            assert forall|x: int| 0 <= x < i + 1 implies in_class(#[trigger] col@[x]@, VClass { kind, nullable }) by {
                if x < i {
                    if col@[x]@ is Null {} else {}
                }
            }
        }
        i = i + 1;
    }
    Some(VClass { kind, nullable })
}

pub fn env_classes<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>) -> (r: Option<Vec<VClass>>)
    requires env_ok(env, db),
    ensures
        r matches Some(cls) ==> forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==>
            #[trigger] row_in(env_row(db, env, tup), cls@),
{
    let mut cls: Vec<VClass> = Vec::new();
    let nc = env.ctx.len();
    let mut i: usize = 0;
    while i < nc
        invariant
            env_ok(env, db),
            nc == env.ctx@.len(),
            i <= nc,
            row_in(svals_view(env.ctx@.subrange(0, i as int)), cls@),
        decreases nc - i,
    {
        let v = env.ctx[i];
        let ev = to_eval(v);
        let c = match const_class_exec(&ev) { Some(c) => c, None => { return None; } };
        proof {
            lemma_const_class(ev@);
            let pre = svals_view(env.ctx@.subrange(0, i as int));
            assert(svals_view(env.ctx@.subrange(0, i as int + 1)) =~= pre + seq![v@]);
            assert(row_in(seq![v@], seq![c]));
            lemma_row_in_concat(pre, cls@, seq![v@], seq![c]);
        }
        cls.push(c);
        proof {
            assert(cls@ =~= old_cls_plus(cls@));
        }
        i = i + 1;
    }
    proof {
        assert(env.ctx@.subrange(0, nc as int) =~= env.ctx@);
    }
    let sch = schema_exec();
    let m = env.inputs.len();
    let mut k: usize = 0;
    while k < m
        invariant
            env_ok(env, db),
            view_schema(sch@) == schema_spec(),
            m == env.inputs@.len(),
            k <= m,
            forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==>
                #[trigger] row_in(svals_view(env.ctx@) + tuple_row_k(db, env.inputs@, tup, k as nat), cls@),
        decreases m - k,
    {
        let ic: Vec<VClass> = match &env.inputs[k] {
            Input::Base(t) => {
                proof { assert(input_wf(db, &env.inputs@[k as int])); }
                let c = table_classes_exec(&sch[*t]);
                proof {
                    assert(view_table_schema(sch@[*t as int]) == schema_spec()[*t as int]);
                    lemma_table_rows_in(db, *t as int);
                }
                c
            },
            Input::Mat(mr) => {
                proof { assert(input_wf(db, &env.inputs@[k as int])); }
                match mrel_classes(mr) { Some(c) => c, None => { return None; } }
            },
        };
        proof {
            assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
                #[trigger] row_in(svals_view(env.ctx@) + tuple_row_k(db, env.inputs@, tup, (k + 1) as nat), cls@ + ic@) by {
                let a = svals_view(env.ctx@) + tuple_row_k(db, env.inputs@, tup, k as nat);
                let b = slot_row(db, &env.inputs@[k as int], tup[k as int]);
                assert(row_in(a, cls@));
                assert(tup[k as int] < input_len(db, &env.inputs@[k as int]));
                lemma_slot_in(db, &env.inputs@[k as int], tup[k as int], ic@);
                lemma_row_in_concat(a, cls@, b, ic@);
                assert(svals_view(env.ctx@) + tuple_row_k(db, env.inputs@, tup, (k + 1) as nat) =~= a + b);
            }
        }
        let mut ic2 = ic;
        cls.append(&mut ic2);
        k = k + 1;
    }
    Some(cls)
}

/// Helper for an extensional equality of a pushed vector (no-op).
spec fn old_cls_plus(s: Seq<VClass>) -> Seq<VClass> { s }

pub open spec fn input_classes_ok<'a>(db: Database, inp: &Input<'a>, ic: Seq<VClass>) -> bool {
    forall|id: u32| (id as int) < input_len(db, inp) ==> #[trigger] row_in(slot_row(db, inp, id), ic)
}

proof fn lemma_slot_in<'a>(db: Database, inp: &Input<'a>, id: u32, ic: Seq<VClass>)
    requires input_classes_ok(db, inp, ic), (id as int) < input_len(db, inp),
    ensures row_in(slot_row(db, inp, id), ic),
{
}

pub fn mrel_classes<'a>(m: &MRel<'a>) -> (r: Option<Vec<VClass>>)
    requires mrel_wf(m),
    ensures
        r matches Some(cls) ==> cls@.len() == m.width
            && forall|i: int| 0 <= i < m.len ==> #[trigger] row_in(mrel_row(m, i), cls@),
{
    let mut cls: Vec<VClass> = Vec::new();
    let w = m.width;
    let mut c: usize = 0;
    while c < w
        invariant
            mrel_wf(m),
            w == m.width,
            c <= w,
            cls@.len() == c,
            forall|j: int| 0 <= j < c ==> col_in(m.cols@[j]@, m.len as int, #[trigger] cls@[j]),
        decreases w - c,
    {
        let cl = col_class(&m.cols[c], m.len)?;
        cls.push(cl);
        c = c + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < m.len implies #[trigger] row_in(mrel_row(m, i), cls@) by {
            assert forall|j: int| 0 <= j < mrel_row(m, i).len() implies in_class(#[trigger] mrel_row(m, i)[j], cls@[j]) by {
                assert(col_in(m.cols@[j]@, m.len as int, cls@[j]));
            }
        }
    }
    Some(cls)
}

/// Every conjunct is total: a `Plain` one by the class analysis on the block's environment classes `cls`, a
/// precomputed one by its plan; then every conjunct evaluates without error on every full tuple.
pub fn check_total<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, cls: &Vec<VClass>, Ghost(db): Ghost<Database>) -> (r: bool)
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
    ensures r ==> conjs_total(db, env, conj_views(conjs@)),
{
    let sch = schema_exec();
    let n = conjs.len();
    let mut j: usize = 0;
    while j < n
        invariant
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            view_schema(sch@) == schema_spec(),
            n == conjs@.len(),
            j <= n,
            forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
            forall|i: int| 0 <= i < j ==> subs.entries@[i] is Plain ==> pred_total(schema_spec(), cls@, view_pred(*#[trigger] conjs@[i])),
        decreases n - j,
    {
        let plain = match &subs.entries[j] { SubEntry::Plain => true, _ => false };
        if plain && !pred_total_exec(&sch, cls, conjs[j]) {
            return false;
        }
        j = j + 1;
    }
    proof {
        let cv = conj_views(conjs@);
        assert forall|i: int, tup: Seq<u32>| 0 <= i < cv.len() && full_tuple(db, env.inputs@, tup) implies
            #[trigger] eval_pred(db, env_row(db, env, tup), cv[i]) is Ok by {
            assert(cv[i] == view_pred(*conjs@[i]));
            assert(entry_total(db, env, view_pred(*conjs@[i]), subs.entries@[i]));
            if subs.entries@[i] is Plain {
                assert(pred_total(schema_spec(), cls@, view_pred(*conjs@[i])));
                assert(row_in(env_row(db, env, tup), cls@));
                lemma_pred_total(db, env_row(db, env, tup), cls@, cv[i]);
            }
        }
    }
    true
}

} // verus!
