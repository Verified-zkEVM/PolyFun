/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.Semantics
public import ToCslib.Control.Monad.Iterate

/-!
# Unfolding the evaluator and the denotation of D

`CostD/Semantics.lean` unfolds the evaluator `Tm.eval` at most constructors of D. This file adds
the rest of the constructors of the first-order fragment, and the denotation `Tm.den` at each of
them. Each lemma is the call-by-value reading of one constructor: the arguments from left to right,
then the constructor's own step.

A loop unfolds in two ways. Without ticks, `iterT` is `Nat.iterateM` of its body
(`iterT_untimed_eq_iterateM`), so the denotation of `iter n (λ x. body) i` is `Nat.iterateM` of the
body (`Tm.den_iterLam`). With ticks, a loop of `n + 1` rounds runs one step and one body, then `n`
rounds (`iterT_succ'`), the order in which a budget pays for them.

## Main statements

* `IPFunctor.CostD.iterT_untimed_eq_iterateM`, `IPFunctor.CostD.iterT_succ'`: the two unfoldings
  of a loop.
* `IPFunctor.CostD.Tm.eval_pair`, `IPFunctor.CostD.Tm.eval_iterLam` and their siblings: the
  evaluator at the constructors of the first-order fragment that `CostD/Semantics.lean` does not
  unfold.
* `IPFunctor.CostD.Tm.den_var`, `IPFunctor.CostD.Tm.den_iterLam` and their siblings: the
  denotation at each constructor of the first-order fragment.
-/

public section

universe u

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature PFunctor

/-! ## Loops -/

section Loop

variable {B : Ground.{u}} {E : Effect B} {Q : PFunctor.{u, u}} {ω : Type u}

/-- Without ticks, a loop of D is `Nat.iterateM` of its body. -/
theorem iterT_untimed_eq_iterateM {c : Ty B.G} (π : Price B PUnit)
    (f : Val B E.toPFunctor (.arr c c)) (i : Val B E.toPFunctor c) (n : ℕ) :
    iterT (Runner.untimed E) π f i n = Nat.iterateM n f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterT_succ, ih, Nat.iterateM_succ]
    exact congrArg (Nat.iterateM n f i >>= ·) (funext fun s => pure_bind _ _)

/-- A loop of `n + 1` rounds records one step, runs the body once, and then runs `n` rounds from
its result. -/
theorem iterT_succ' (R : Runner E Q ω) (π : Price B ω) {c : Ty B.G} (f : Val B Q (.arr c c))
    (i : Val B Q c) (n : ℕ) :
    iterT R π f i (n + 1) = (R.step π.step >>= fun _ => f i) >>= fun s => iterT R π f s n := by
  induction n generalizing i with
  | zero => simp only [iterT_succ, iterT_zero, pure_bind, bind_pure]
  | succ n ih =>
    rw [iterT_succ, ih, bind_assoc]
    simp only [iterT_succ]

end Loop

namespace Tm

/-! ## The evaluator at each constructor -/

section Eval

variable {B : Ground.{u}} {E : Effect B} {ω : Type u} (π : Price B ω) {Γ : List (Ty B.G)}
  {a b c : Ty B.G} (η : Env (Val B (Ticked E.toPFunctor ω)) Γ)

/-- Unfolding lemma of `Tm.eval` at the unit. -/
theorem eval_unit : (Tm.unit (E := E) (Γ := Γ)).eval π η = pure PUnit.unit :=
  rfl

/-- Unfolding lemma of `Tm.eval` at a pair: the first component, then the second. -/
theorem eval_pair (x : Tm E Γ a) (y : Tm E Γ b) :
    (Tm.pair x y).eval π η = x.eval π η >>= fun v => y.eval π η >>= fun w => pure (v, w) :=
  rfl

/-- Unfolding lemma of `Tm.eval` at a first projection. -/
theorem eval_fst (p : Tm E Γ (.prod a b)) :
    (Tm.fst p).eval π η = p.eval π η >>= fun v => pure v.1 :=
  rfl

/-- Unfolding lemma of `Tm.eval` at a second projection. -/
theorem eval_snd (p : Tm E Γ (.prod a b)) :
    (Tm.snd p).eval π η = p.eval π η >>= fun v => pure v.2 :=
  rfl

/-- Unfolding lemma of `Tm.eval` at a left injection. -/
theorem eval_inl (x : Tm E Γ a) :
    (Tm.inl (b := b) x).eval π η = x.eval π η >>= fun v => pure (Sum.inl v) :=
  rfl

/-- Unfolding lemma of `Tm.eval` at a right injection. -/
theorem eval_inr (y : Tm E Γ b) :
    (Tm.inr (a := a) y).eval π η = y.eval π η >>= fun v => pure (Sum.inr v) :=
  rfl

/-- Unfolding lemma of `Tm.eval` at an `iter` of an abstraction: the counter and the seed, then
the iteration of the body. -/
theorem eval_iterLam (n : Tm E Γ .nat) (body : Tm E (c :: Γ) c) (i : Tm E Γ c) :
    (Tm.iter n (Tm.lam body) i).eval π η =
      n.eval π η >>= fun k => i.eval π η >>= fun s =>
        iterT (Runner.timed E ω) π (fun x => body.eval π (Env.cons x η)) s k.down :=
  rfl

end Eval

/-! ## The denotation at each constructor -/

section Den

variable {B : Ground.{u}} {E : Effect B} {Γ : List (Ty B.G)} {a b c : Ty B.G}
  (η : Env (Val B E.toPFunctor) Γ)

/-- Unfolding lemma of `Tm.den` at a variable. -/
theorem den_var (x : ScopedVar Γ a) : (Tm.var (E := E) x).den η = pure (η a x) :=
  rfl

/-- Unfolding lemma of `Tm.den` at a `letE`: the bound term, then the body. -/
theorem den_letE (e : Tm E Γ a) (body : Tm E (a :: Γ) b) :
    (Tm.letE e body).den η = e.den η >>= fun v => body.den (Env.cons v η) :=
  rfl

/-- Unfolding lemma of `Tm.den` at a `seq`: the first term, then the second. -/
theorem den_seq (e : Tm E Γ a) (body : Tm E Γ b) :
    (Tm.seq e body).den η = e.den η >>= fun _ => body.den η :=
  rfl

/-- Unfolding lemma of `Tm.den` at a literal. -/
theorem den_lit (g : B.G) (v : B.den g) : (Tm.lit (E := E) (Γ := Γ) g v).den η = pure v :=
  rfl

/-- Unfolding lemma of `Tm.den` at a natural-number literal. -/
theorem den_natLit (n : ℕ) : (Tm.natLit (E := E) (Γ := Γ) n).den η = pure ⟨n⟩ :=
  rfl

/-- Unfolding lemma of `Tm.den` at a primitive operation: the argument, then the operation at its
data, with the result read as a value. -/
theorem den_prim {a b : FOTy B.G} (p : B.Prim a b) (x : Tm E Γ a.toTy) :
    (Tm.prim p x).den η = x.den η >>= fun v => pure (Val.ofData b (B.apply p (Val.toData a v))) :=
  rfl

/-- Unfolding lemma of `Tm.den` at the unit. -/
theorem den_unit : (Tm.unit (E := E) (Γ := Γ)).den η = pure PUnit.unit :=
  rfl

/-- Unfolding lemma of `Tm.den` at a pair: the first component, then the second. -/
theorem den_pair (x : Tm E Γ a) (y : Tm E Γ b) :
    (Tm.pair x y).den η = x.den η >>= fun v => y.den η >>= fun w => pure (v, w) :=
  rfl

/-- Unfolding lemma of `Tm.den` at a first projection. -/
theorem den_fst (p : Tm E Γ (.prod a b)) :
    (Tm.fst p).den η = p.den η >>= fun v => pure v.1 :=
  rfl

/-- Unfolding lemma of `Tm.den` at a second projection. -/
theorem den_snd (p : Tm E Γ (.prod a b)) :
    (Tm.snd p).den η = p.den η >>= fun v => pure v.2 :=
  rfl

/-- Unfolding lemma of `Tm.den` at a left injection. -/
theorem den_inl (x : Tm E Γ a) :
    (Tm.inl (b := b) x).den η = x.den η >>= fun v => pure (Sum.inl v) :=
  rfl

/-- Unfolding lemma of `Tm.den` at a right injection. -/
theorem den_inr (y : Tm E Γ b) :
    (Tm.inr (a := a) y).den η = y.den η >>= fun v => pure (Sum.inr v) :=
  rfl

/-- Unfolding lemma of `Tm.den` at a `case`: the scrutinee, then the branch of its side. -/
theorem den_case (s : Tm E Γ (.sum a b)) (l : Tm E (a :: Γ) c) (r : Tm E (b :: Γ) c) :
    (Tm.case s l r).den η =
      s.den η >>= Sum.elim (fun x => l.den (Env.cons x η)) (fun y => r.den (Env.cons y η)) := by
  change s.den η >>= _ = s.den η >>= _
  congr 1
  funext v
  cases v <;> rfl

/-- Unfolding lemma of `Tm.den` at an `iter` of an abstraction: the counter and the seed, then
`Nat.iterateM` of the body. -/
theorem den_iterLam (n : Tm E Γ .nat) (body : Tm E (c :: Γ) c) (i : Tm E Γ c) :
    (Tm.iter n (Tm.lam body) i).den η =
      n.den η >>= fun k => i.den η >>= fun s =>
        Nat.iterateM k.down (fun x => body.den (Env.cons x η)) s := by
  change n.den η >>= (fun k => i.den η >>= fun s =>
    iterT (Runner.untimed E) (Price.unit B) (fun x => body.den (Env.cons x η)) s k.down) = _
  simp only [iterT_untimed_eq_iterateM]

/-- Unfolding lemma of `Tm.den` at a call: the argument, then the call at its data, with the answer
read as a value. -/
theorem den_query (e : E.E) (x : Tm E Γ (E.dom e).toTy) :
    (Tm.query e x).den η =
      x.den η >>= fun v =>
        PFunctor.FreeM.lift (P := E.toPFunctor) ⟨e, Val.toData (E.dom e) v⟩ >>= fun y =>
          pure (Val.ofData (E.cod e) y) :=
  rfl

end Den

end Tm

end IPFunctor.CostD
