/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Events.Exception
public import PolyFun.ITree.Bisim.Bind

/-! # Laws for exception interpretation

This file proves exact computation rules for `ITree.interpExcept` and `ITree.runExcept`, defined
in `PolyFun/ITree/Events/Exception.lean`. A return becomes `Except.ok`, and the first exception
terminates the interpretation as `Except.error`. External events and silent steps are preserved.

## Main statements

* `ITree.interpExcept_pure`, `ITree.interpExcept_step`, `ITree.interpExcept_throw`,
  `ITree.interpExcept_query_external`: the computation rule for each kind of node.
* `ITree.interpExcept_bind`: interpreting a bind equals the bind of the exception transformer. An
  error from the first tree skips the continuation.
-/

@[expose] public section

universe uε uEA uB uα uβ

namespace ITree

variable {ε : Type uε} {E : PFunctor.{uEA, uB}} {α : Type uα}

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the proofs below need `(ExceptE ε + E).B (.inl e)` to unfold to `PEmpty`
there, which goes through the sum functor's `Sum.elim` child family.
`implicit_reducible` restores that without touching simp or typeclass
resolution. -/
attribute [local implicit_reducible] Sum.elim

/-- Interpreting a return gives its value as `Except.ok`. -/
@[simp] theorem interpExcept_pure (r : α) :
    interpExcept (ε := ε) (E := E)
      (pure (F := (ExceptE.{uε, uB} ε + E :
        PFunctor.{max uε uEA, uB})) r) =
      pure (.ok r) := by
  have hstep : interpExceptStep
      (pure (F := (ExceptE.{uε, uB} ε + E :
        PFunctor.{max uε uEA, uB})) r) =
      .mk (.pure (.ok r)) PEmpty.elim := by
    simp [interpExceptStep]
  exact eq_pure_of_dest (shape'_corec_eq _ _ hstep)

/-- Interpreting a silent step gives a silent step before the interpreted continuation. -/
@[simp] theorem interpExcept_step
    (t : ITree (ExceptE.{uε, uB} ε + E :
      PFunctor.{max uε uEA, uB}) α) :
    interpExcept (step t) = step (interpExcept t) := by
  have hstep : interpExceptStep (step t) = .mk .step (fun _ => t) := by
    simp [interpExceptStep]
  exact eq_step_of_dest (c := fun _ => interpExcept t) (shape'_corec_eq _ _ hstep)

/-- Interpreting a throw immediately returns the error. -/
@[simp] theorem interpExcept_throw (e : ε)
    (k : PEmpty.{uB + 1} →
      ITree (ExceptE.{uε, uB} ε + E : PFunctor.{max uε uEA, uB}) α) :
    interpExcept (query (Sum.inl (α := ε) (β := E.A) e) k) = pure (.error e) := by
  have hstep : interpExceptStep (query (.inl e) k) = .mk (.pure (.error e)) PEmpty.elim := by
    simp [interpExceptStep]
  exact eq_pure_of_dest (shape'_corec_eq _ _ hstep)

/-- Interpreting an external event leaves it visible and interprets each continuation. -/
@[simp] theorem interpExcept_query_external (e : E.A)
    (k : E.B e →
      ITree (ExceptE.{uε, uB} ε + E : PFunctor.{max uε uEA, uB}) α) :
    interpExcept (query (Sum.inr (α := ε) (β := E.A) e) k) =
      query e (fun b => interpExcept (k b)) := by
  have hstep : interpExceptStep (query (.inr e) k) = .mk (.query e) k := by
    simp [interpExceptStep]
  exact eq_query_of_dest (shape'_corec_eq _ _ hstep)

/-- Exception interpretation is the canonical exception-transformer monad
morphism: a prior error bypasses the continuation. -/
theorem interpExcept_bind
    {β : Type uβ}
    (t : ITree (ExceptE.{uε, uB} ε + E :
      PFunctor.{max uε uEA, uB}) α)
    (k : α → ITree (ExceptE.{uε, uB} ε + E :
      PFunctor.{max uε uEA, uB}) β) :
    interpExcept (bind t k) =
      bind (interpExcept t) (fun
        | .error e => pure (.error e)
        | .ok a => interpExcept (k a)) := by
  let next : Except ε α → ITree E (Except ε β)
    | .error e => pure (.error e)
    | .ok a => interpExcept (k a)
  refine bisim_of_step (fun u => interpExcept (bind u k))
    (fun u => bind (interpExcept u) next) ?_ t
  intro u
  induction u using shape_cases with
  | pure r =>
      rw [bind_pure_left, interpExcept_pure, bind_pure_left]
      exact .refl _
  | step u =>
      simp only [bind_step, interpExcept_step]
      exact .step u
  | query a c =>
      cases a with
      | inl e =>
          simp only [bind_query, interpExcept_throw, bind_pure_left]
          exact .refl _
      | inr e =>
          simp only [bind_query, interpExcept_query_external]
          exact .query e c

@[simp] theorem runExcept_eq_interpExcept
    (t : ITree (ExceptE.{uε, uB} ε + E :
      PFunctor.{max uε uEA, uB}) α) :
    runExcept t = interpExcept t := rfl

end ITree
