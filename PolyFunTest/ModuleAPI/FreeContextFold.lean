/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.Measure.Context

/-!
# The fold through a context, through ordinary imports

The bodies of `PFunctor.FreeM.Context.wpFold` and `PFunctor.FreeM.Context.withHole` are public.
The first examples state one step of each by `rfl`. With either body hidden the module itself
does not build, since it proves these equations by `rfl`.

The body of `PFunctor.FreeM.Context.reach` is hidden. Its example checks that `rfl` does not
prove the equation of one frame, and proves it with `reach_cons`.

The last example states that plugging is sequencing, in the monadic spelling of a consumer.
-/

open MeasureTheory
open scoped ENNReal

universe uA uB v w

namespace PolyFunTest.ModuleAPI.FreeContextFold

open PFunctor PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} [∀ a, DecidableEq (P.B a)] {α : Type v}

/-! ## Public bodies -/

example {l : Type w} (Φ : OpSpec P l) (fr : Frame P α) (ctx : Context P α) (post : α → l)
    (x : l) :
    Context.wpFold Φ (fr :: ctx) post x =
      Φ fr.fst.1 fun b =>
        if h : b = fr.fst.2 then Context.wpFold Φ ctx post x
        else wpFold Φ (fr.snd ⟨b, h⟩) post :=
  rfl

example (fr : Frame P α) (ctx : Context P α) :
    Context.withHole (fr :: ctx) =
      FreeM.liftBind fr.fst.1 fun b =>
        if h : b = fr.fst.2 then Context.withHole ctx else (fr.snd ⟨b, h⟩).map some :=
  rfl

/-! ## A hidden body with a public equation -/

example [∀ a, MeasurableSpace (P.B a)] (ν : (a : P.A) → Measure (P.B a)) (fr : Frame P α)
    (ctx : Context P α) :
    Context.reach ν (fr :: ctx) = ν fr.fst.1 {fr.fst.2} * Context.reach ν ctx := by
  fail_if_success rfl
  exact Context.reach_cons ν fr ctx

/-! ## Monadic spelling -/

example {P : PFunctor.{0, 0}} [∀ a, DecidableEq (P.B a)] {α : Type} (ctx : Context P α)
    (r : FreeM P α) :
    (do
      let o ← Context.withHole ctx
      match o with
      | none => r
      | some y => pure y) = Context.plug ctx r := by
  rw [Context.plug_eq_withHole_bind]
  refine congrArg (FreeM.bind (Context.withHole ctx)) (funext fun o => ?_)
  cases o <;> rfl

end PolyFunTest.ModuleAPI.FreeContextFold
