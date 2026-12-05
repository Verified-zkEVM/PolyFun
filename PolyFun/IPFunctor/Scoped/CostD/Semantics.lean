/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.Syntax
public import PolyFun.IPFunctor.Scoped.CostD.Tree
public import PolyFun.IPFunctor.Scoped.CBVInterpretation

/-!
# Evaluator and denotation of the cost language D

D is read call by value (`CBVInterpretation`) into free programs over an interface `Q`. The
reading is parametric in a `Runner`: how a call of the effect signature runs in `Q`, and how a
step of a given price is recorded. A value of a function type is a Kleisli arrow
`Val a → PFunctor.FreeM Q (Val b)` (`Val`).

The steps that are priced are those of the weak call-by-value λ-calculus L of Forster, Kunze and
Roth [FKR20]: an application, a `letE` (priced as the β-redex `(λx. b) e`), a `seq`, a branch of
`case` and each iteration of `iter` cost one step of price `Price.step`; a primitive operation
`p` at the argument `v` costs `Price.prim p v`. Variables, literals, abstractions, pairs,
projections and injections are free. Both prices are fields of `Price`, and this file fixes
neither. The intended instance prices a β-step at one and an arithmetic operation by the size of
its argument.

The two instances are:

* `Tm.eval`: the evaluator, into `Ticked E.toPFunctor ω`, with a tick of the step's price at
  every step (`Runner.timed`).
* `Tm.den`: the denotation, into `E.toPFunctor`, without ticks (`Runner.untimed`).

## Main definitions

* `Val`: the values of D at a type, for programs over an interface `Q`.
* `Val.ofFirstOrder`: a value of a first-order type, read over another interface.
* `Price`, `Price.unit`: the prices of the steps, and the trivial price record.
* `Runner`, `Runner.timed`, `Runner.untimed`: how calls run and how steps are recorded.
* `iterT`, `coreCBV`, `queryCBV`, `cbv`: the call-by-value algebra of D.
* `Tm.eval`, `Tm.den`: the evaluator and the denotation.

## Main statements

* `Tm.eval_app`, `Tm.eval_letE`, `Tm.eval_seq`, `Tm.eval_prim`, `Tm.eval_case`,
  `Tm.eval_iter`, `Tm.eval_query`: the evaluator at each constructor that takes a step.

## Implementation notes

The definitions of the algebra and of its two instances are exposed, since the equations of the
evaluator and the relation between the evaluator and the denotation hold by their reduction.

## Omitted constructors

The fragment has no

* inductive or dependent types: `mu`, `imu`, `pi`, `sig` with `con`, `fold`, `icon`, `ifold`,
  `ptab`, `papp`, `spair`, `scase`, `fcase`;
* lists: `nil`, `cons`, `lcase`, `foldl`;
* conditional `ite`;
* effect constructors `sample`, `get`, `set`, `fail`.

Effects are calls of an effect signature (`query`); booleans are a ground type, with `case` on
`unit ⊕ unit`.

## References

* [FKR20] Forster, Kunze and Roth, *The weak call-by-value λ-calculus is
  reasonable for both time and space*, POPL 2020.
-/

public section

universe u

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature PFunctor

variable {B : Ground.{u}}

/-- The values of D for programs over the interface `Q`: the values of the ground types, unit,
natural numbers, pairs, sums, and Kleisli arrows at function types. -/
@[expose, reducible] def Val (B : Ground.{u}) (Q : PFunctor.{u, u}) : Ty B.G → Type u
  | .base g => B.den g
  | .unit => PUnit
  | .nat => ULift ℕ
  | .prod a b => Val B Q a × Val B Q b
  | .sum a b => Val B Q a ⊕ Val B Q b
  | .arr a b => Val B Q a → PFunctor.FreeM Q (Val B Q b)

/-- A value of a first-order type, read as a value for programs over another interface. Such a
value contains no closure, so the reading changes no data. -/
@[expose] def Val.ofFirstOrder {Q Q' : PFunctor.{u, u}} :
    (a : Ty B.G) → a.FirstOrder → Val B Q a → Val B Q' a
  | .base _, _, v => v
  | .unit, _, v => v
  | .nat, _, v => v
  | .prod a b, h, v => (ofFirstOrder a h.1 v.1, ofFirstOrder b h.2 v.2)
  | .sum a b, h, v => v.map (ofFirstOrder a h.1) (ofFirstOrder b h.2)
  | .arr _ _, h, _ => h.elim

/-- The prices of the evaluation steps of D in the cost codomain `ω`. -/
structure Price (B : Ground.{u}) (ω : Type u) where
  /-- The price of a β-step: an application, a `letE`, a `seq`, a branch, an iteration. -/
  step : ω
  /-- The price of a primitive operation at its argument. -/
  prim : {g h : B.G} → B.Prim g h → B.den g → ω

/-- How the evaluator runs in the interface `Q`: the calls of the effect signature `E`, and the
record of a step of price `w`. A runner carries no state. -/
structure Runner (E : Effect B) (Q : PFunctor.{u, u}) (ω : Type u) where
  /-- Run the operation `e` at an argument. -/
  call : (e : E.E) → B.den (E.dom e) → PFunctor.FreeM Q (B.den (E.cod e))
  /-- Record a step of price `w`. -/
  step : ω → PFunctor.FreeM Q PUnit

variable {E : Effect B} {Q : PFunctor.{u, u}} {ω : Type u}

/-- `iterT R π f i n` applies `f` to `i`, `n` times, with one step before each application. -/
@[expose] def iterT (R : Runner E Q ω) (π : Price B ω) {c : Ty B.G} (f : Val B Q (.arr c c))
    (i : Val B Q c) : ℕ → PFunctor.FreeM Q (Val B Q c)
  | 0 => pure i
  | n + 1 => do
    let s ← iterT R π f i n
    R.step π.step
    f s

/-- Unfolding lemma of `iterT` at zero. -/
@[simp] theorem iterT_zero (R : Runner E Q ω) (π : Price B ω) {c : Ty B.G}
    (f : Val B Q (.arr c c)) (i : Val B Q c) : iterT R π f i 0 = pure i := rfl

/-- Unfolding lemma of `iterT` at a successor: `n` rounds, one step, then `f`. -/
theorem iterT_succ (R : Runner E Q ω) (π : Price B ω) {c : Ty B.G}
    (f : Val B Q (.arr c c)) (i : Val B Q c) (n : ℕ) :
    iterT R π f i (n + 1) = iterT R π f i n >>= fun s => R.step π.step >>= fun _ => f s := rfl

/-- The call-by-value reading of the constructors of D without effects. Arguments run from left
to right; an abstraction returns a Kleisli arrow. -/
@[expose] def coreCBV (R : Runner E Q ω) (π : Price B ω) :
    CBVInterpretation (core B) (PFunctor.FreeM Q) (Val B Q)
  | _, .lam _ _, next => pure fun x => next 0 (Env.cons x Env.empty)
  | _, .app _ _, next => do
    let g ← next 0 Env.empty
    let x ← next 1 Env.empty
    R.step π.step
    g x
  | _, .letE _ _, next => do
    let x ← next 0 Env.empty
    R.step π.step
    next 1 (Env.cons x Env.empty)
  | _, .seq _ _, next => do
    let _ ← next 0 Env.empty
    R.step π.step
    next 1 Env.empty
  | _, .lit _ v, _ => pure v
  | _, .natLit n, _ => pure ⟨n⟩
  | _, .prim p, next => do
    let x ← next 0 Env.empty
    R.step (π.prim p x)
    pure (B.apply p x)
  | _, .unit, _ => pure PUnit.unit
  | _, .pair _ _, next => do
    let x ← next 0 Env.empty
    let y ← next 1 Env.empty
    pure (x, y)
  | _, .fst _ _, next => do
    let p ← next 0 Env.empty
    pure p.1
  | _, .snd _ _, next => do
    let p ← next 0 Env.empty
    pure p.2
  | _, .inl _ _, next => do
    let x ← next 0 Env.empty
    pure (Sum.inl x)
  | _, .inr _ _, next => do
    let y ← next 0 Env.empty
    pure (Sum.inr y)
  | _, .case _ _ _, next => do
    let s ← next 0 Env.empty
    R.step π.step
    match s with
    | .inl x => next 1 (Env.cons x Env.empty)
    | .inr y => next 2 (Env.cons y Env.empty)
  | _, .iter _, next => do
    let n ← next 0 Env.empty
    let f ← next 1 Env.empty
    let i ← next 2 Env.empty
    iterT R π f i n.down

/-- The call-by-value reading of the calls: run the argument, then the operation. -/
@[expose] def queryCBV (R : Runner E Q ω) :
    CBVInterpretation (querySignature E) (PFunctor.FreeM Q) (Val B Q)
  | _, .query e, next => do
    let x ← next 0 Env.empty
    R.call e x

/-- The call-by-value reading of D in the runner `R` with the prices `π`. -/
abbrev cbv (R : Runner E Q ω) (π : Price B ω) :
    CBVInterpretation (signature E) (PFunctor.FreeM Q) (Val B Q) :=
  CBVInterpretation.sum (coreCBV R π) (queryCBV R)

/-- The runner of the evaluator: calls of `E` and a tick of the price of each step. -/
@[expose] def Runner.timed (E : Effect B) (ω : Type u) : Runner E (Ticked E.toPFunctor ω) ω where
  call e x := CostD.call (P := E.toPFunctor) ⟨e, x⟩
  step := tick

/-- The runner of the denotation: calls of `E` and no record of steps. -/
@[expose] def Runner.untimed (E : Effect B) : Runner E E.toPFunctor PUnit where
  call e x := PFunctor.FreeM.lift (P := E.toPFunctor) ⟨e, x⟩
  step _ := pure PUnit.unit

/-- Unfolding lemma of `Runner.timed`: a step is a tick. -/
@[simp] theorem Runner.timed_step (E : Effect B) (w : ω) : (Runner.timed E ω).step w = tick w :=
  rfl

/-- Unfolding lemma of `Runner.timed`: a call of `e` is a call of the interface. -/
@[simp] theorem Runner.timed_call (E : Effect B) (e : E.E) (x : B.den (E.dom e)) :
    (Runner.timed E ω).call e x = CostD.call (P := E.toPFunctor) ⟨e, x⟩ := rfl

/-- The prices of the denotation, which records no step. -/
def Price.unit (B : Ground.{u}) : Price B PUnit := ⟨PUnit.unit, fun _ _ => PUnit.unit⟩

namespace Tm

variable {Γ : List (Ty B.G)} {a : Ty B.G}

/-- The evaluator: a tick of the price of each step. -/
@[expose] def eval (π : Price B ω) (t : Tm E Γ a) (η : Env (Val B (Ticked E.toPFunctor ω)) Γ) :
    PFunctor.FreeM (Ticked E.toPFunctor ω) (Val B (Ticked E.toPFunctor ω) a) :=
  t.denoteCBV (cbv (Runner.timed E ω) π) η

/-- The denotation, a program over `E.toPFunctor` without ticks. -/
@[expose] def den (t : Tm E Γ a) (η : Env (Val B E.toPFunctor) Γ) :
    PFunctor.FreeM E.toPFunctor (Val B E.toPFunctor a) :=
  t.denoteCBV (cbv (Runner.untimed E) (Price.unit B)) η

/-! ## The evaluator at each constructor -/

section Eval

variable {b c : Ty B.G} (π : Price B ω) (η : Env (Val B (Ticked E.toPFunctor ω)) Γ)

/-- Unfolding lemma of `Tm.eval` at a variable. -/
@[simp] theorem eval_var (x : ScopedVar Γ a) : (Tm.var (E := E) x).eval π η = pure (η a x) := rfl

/-- Unfolding lemma of `Tm.eval` at an abstraction: the closure of the body. -/
@[simp] theorem eval_lam (body : Tm E (a :: Γ) b) :
    (Tm.lam body).eval π η = pure fun x => body.eval π (Env.cons x η) := rfl

/-- Unfolding lemma of `Tm.eval` at a literal. -/
@[simp] theorem eval_lit (g : B.G) (v : B.den g) : (Tm.lit (E := E) g v).eval π η = pure v := rfl

/-- Unfolding lemma of `Tm.eval` at a natural-number literal. -/
@[simp] theorem eval_natLit (n : ℕ) : (Tm.natLit (E := E) n).eval π η = pure ⟨n⟩ := rfl

/-- Unfolding lemma of `Tm.eval` at an application: the function, the argument, one step, then
the closure at the argument. -/
theorem eval_app (f : Tm E Γ (.arr a b)) (x : Tm E Γ a) :
    (Tm.app f x).eval π η =
      f.eval π η >>= fun g => x.eval π η >>= fun v => tick π.step >>= fun _ => g v := rfl

/-- Unfolding lemma of `Tm.eval` at a `letE`: the bound term, one step, then the body. -/
theorem eval_letE (e : Tm E Γ a) (body : Tm E (a :: Γ) b) :
    (Tm.letE e body).eval π η =
      e.eval π η >>= fun v => tick π.step >>= fun _ => body.eval π (Env.cons v η) := rfl

/-- Unfolding lemma of `Tm.eval` at a `seq`: the first term, one step, then the second. -/
theorem eval_seq (e : Tm E Γ a) (body : Tm E Γ b) :
    (Tm.seq e body).eval π η =
      e.eval π η >>= fun _ => tick π.step >>= fun _ => body.eval π η := rfl

/-- Unfolding lemma of `Tm.eval` at a primitive operation: the argument, then a tick of the
price of the operation at the value of the argument. -/
theorem eval_prim {g h : B.G} (p : B.Prim g h) (x : Tm E Γ (.base g)) :
    (Tm.prim p x).eval π η =
      x.eval π η >>= fun v => tick (π.prim p v) >>= fun _ => pure (B.apply p v) := rfl

/-- Unfolding lemma of `Tm.eval` at a `case`: the scrutinee, one step, then the branch of its
side. -/
theorem eval_case (s : Tm E Γ (.sum a b)) (l : Tm E (a :: Γ) c) (r : Tm E (b :: Γ) c) :
    (Tm.case s l r).eval π η =
      s.eval π η >>= fun v => tick π.step >>= fun _ =>
        Sum.elim (fun x => l.eval π (Env.cons x η)) (fun y => r.eval π (Env.cons y η)) v := by
  refine congrArg (s.eval π η >>= ·) (funext fun v => ?_)
  cases v <;> rfl

/-- Unfolding lemma of `Tm.eval` at an `iter`: the counter, the function and the seed, then the
iteration `iterT`. -/
theorem eval_iter (n : Tm E Γ .nat) (f : Tm E Γ (.arr c c)) (i : Tm E Γ c) :
    (Tm.iter n f i).eval π η =
      n.eval π η >>= fun k => f.eval π η >>= fun g => i.eval π η >>= fun v =>
        iterT (Runner.timed E ω) π g v k.down := rfl

/-- Unfolding lemma of `Tm.eval` at a call: the argument, then the call at its value. -/
theorem eval_query (e : E.E) (x : Tm E Γ (.base (E.dom e))) :
    (Tm.query e x).eval π η =
      x.eval π η >>= fun v => CostD.call (P := E.toPFunctor) ⟨e, v⟩ := rfl

end Eval

end Tm

end IPFunctor.CostD
