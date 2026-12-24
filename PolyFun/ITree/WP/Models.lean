/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.ITree.DomainLaws
public import PolyFun.ITree.Free
public import PolyFun.ITree.WP.Basic

/-!
# One spec across program models

A per-operation spec `Φ : OpSpec F l` is read on several program models, and the readings agree
along the embeddings between them:
* **Free programs.** On a finite program both interaction-tree readings are the fold `wpFold`
  (`ITree.wpTotal_toITree`, `ITree.wpPartial_toITree`). A finite tree has no infinite run, so the
  least and greatest solutions of the one-step equations coincide on it.
* **Larger carriers.** Reading a spec lifted along `ULift` is lifting the reading
  (`ITree.wpTotal_ulift`, `ITree.wpPartial_ulift`), as for the fold.
* **Continuous algebras.** For a continuous algebra, `ITree.denote` is the total reading of the
  algebra seen as a spec (`ITree.denote_eq_wpTotal`). Both are least solutions of the same
  equations. A resumption's denotation is then the total reading of its interaction tree
  (`PFunctor.Resumption.denote_eq_wpTotal`).

Together with the sandwich `ITree.wpTotal_le_le_wpPartial`, this places each reading. Every reading
of a tree that solves the one-step equations lies between the total and partial readings, and all
of them agree with the fold on finite programs.
-/

@[expose] public section

universe uA uB uα w

open OmegaCompletePartialOrder PFunctor

namespace ITree

variable {F : PFunctor.{uA, uB}} {α : Type uα} {l : Type w} [CompleteLattice l]

/-! ## Finite programs -/

section Free

variable {Φ : OpSpec F l} (hΦ : Φ.Monotone)
include hΦ

/-- On a finite program, total correctness is the fold of the spec. -/
theorem wpTotal_toITree (x : FreeM F α) (post : α → l) :
    wpTotal Φ (FreeM.toITree x) post = FreeM.wpFold Φ x post := by
  induction x with
  | pure a =>
    rw [FreeM.toITree_pure, wpTotal_pure hΦ, FreeM.wpFold_pure]
  | lift_bind a r ih =>
    rw [← FreeM.liftBind_eq, FreeM.toITree_liftBind, wpTotal_query hΦ, FreeM.wpFold_liftBind]
    exact congrArg (Φ a) (funext ih)

/-- On a finite program, partial correctness is the fold of the spec. -/
theorem wpPartial_toITree (x : FreeM F α) (post : α → l) :
    wpPartial Φ (FreeM.toITree x) post = FreeM.wpFold Φ x post :=
  -- The partial reading is the total reading in the order dual.
  have hdual : OpSpec.Monotone (l := lᵒᵈ) Φ := fun a _ _ h => hΦ a h
  wpTotal_toITree hdual x post

end Free

/-! ## Lifting the carrier -/

section ULift

universe w'

variable {Φ : OpSpec F l} (hΦ : Φ.Monotone)
include hΦ

/-- Reading a lifted spec is lifting the reading, with the postcondition read through
`ULift.down`. A reading valued in a small universe, such as `Prop`, so reaches the result universe
that `MAlgOrdered` needs. -/
theorem wpTotal_ulift (t : ITree F α) (post : α → ULift.{w'} l) :
    wpTotal Φ.ulift t post = ⟨wpTotal Φ t fun a => (post a).down⟩ :=
  le_antisymm
    (wpTotal_le_of_wpStepFun_le
      (X := fun t => (⟨wpTotal Φ t fun a => (post a).down⟩ : ULift.{w'} l))
      (wpStepFun_eq_self _ _
        (fun r => by rw [wpTotal_pure hΦ])
        (fun t => by rw [wpTotal_step hΦ])
        (fun a k => by rw [wpTotal_query hΦ]; rfl)).le t)
    (wpTotal_le_of_wpStepFun_le (X := fun t => (wpTotal Φ.ulift t post).down)
      (wpStepFun_eq_self _ _
        (fun r => by rw [wpTotal_pure hΦ.ulift])
        (fun t => by rw [wpTotal_step hΦ.ulift])
        (fun a k => by rw [wpTotal_query hΦ.ulift]; rfl)).le t)

/-- Reading a lifted spec partially is lifting the partial reading. -/
theorem wpPartial_ulift (t : ITree F α) (post : α → ULift.{w'} l) :
    wpPartial Φ.ulift t post = ⟨wpPartial Φ t fun a => (post a).down⟩ :=
  have hdual : OpSpec.Monotone (l := lᵒᵈ) Φ := fun a _ _ h => hΦ a h
  wpTotal_ulift hdual t post

end ULift

end ITree

/-! ## Continuous algebras -/

namespace PFunctor.Resumption.ContinuousAlgebra

variable {F : PFunctor.{uA, uB}} {l : Type w} [CompleteLattice l]

/-- A continuous algebra read as a per-operation spec. -/
def toOpSpec (alg : ContinuousAlgebra F l) : OpSpec F l :=
  fun a k => alg a k

/-- A continuous algebra, read as a per-operation spec, is monotone. -/
theorem toOpSpec_monotone (alg : ContinuousAlgebra F l) : alg.toOpSpec.Monotone :=
  fun a _ _ h => (alg a).monotone h

end PFunctor.Resumption.ContinuousAlgebra

namespace ITree

variable {F : PFunctor.{uA, uB}} {α : Type uα} {l : Type w} [CompleteLattice l]

section Denote

variable (alg : Resumption.ContinuousAlgebra F l)

theorem domainStep_eq_wpStepFun (post : α → l) :
    ⇑(domainStep post alg) = wpStepFun alg.toOpSpec post := by
  funext X t
  simp only [domainStep, ContinuousHom.ofFun_apply, wpStepFun]
  rcases shape' t with ⟨_ | _ | _, _⟩ <;> rfl

/-- The continuous denotation is the total reading of the algebra, read as a spec: both are least
solutions of the same one-step equations. -/
theorem denote_eq_wpTotal (post : α → l) (t : ITree F α) :
    denote post alg t = wpTotal alg.toOpSpec t post :=
  le_antisymm
    (denote_le post alg (wpTotal alg.toOpSpec · post)
      (by rw [domainStep_eq_wpStepFun, wpStepFun_wpTotal alg.toOpSpec_monotone]) t)
    (wpTotal_le_of_wpStepFun_le (wpStepFun_eq_self _ _
      (denote_pure post alg) (denote_step post alg) (denote_query post alg)).le t)

end Denote

end ITree

namespace PFunctor.Resumption

universe uA' uB' uα' w'

variable {F : PFunctor.{uA', uB'}} {α : Type uα'} {l : Type w'} [CompleteLattice l]

/-- A resumption's continuous denotation is the total reading of its interaction tree. -/
theorem denote_eq_wpTotal (alg : ContinuousAlgebra F l) (post : α → l) (r : Resumption F α) :
    denote post alg r = ITree.wpTotal alg.toOpSpec r.toITree post := by
  rw [← ITree.denote_toITree, ITree.denote_eq_wpTotal]

end PFunctor.Resumption
