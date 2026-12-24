/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Resumption.Domain

/-!
# Fusion and substitution for continuous resumption interpretations

This file proves laws of the least interpretation `Resumption.denote` of a resumption under a
continuous algebra, defined in `PolyFun/PFunctor/Resumption/Domain.lean`. Strict continuous maps
that commute with the operation algebra commute with interpretation. Substitution changes the
return interpretation and preserves the query algebra, even for infinite trees and unbounded
branching.

## Main statements

* `PFunctor.Resumption.denote_fusion`: a strict continuous algebra morphism commutes with
  interpretation.
* `PFunctor.Resumption.denote_bind`: the meaning of `bind tree next` interprets each return of
  `tree` by the meaning of its continuation.
-/

public section

open OmegaCompletePartialOrder

namespace PFunctor.Resumption

universe uA uB uα uβ uD uE

variable {P : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ}
  {D : Type uD} {E : Type uE} [OmegaCompletePartialOrder D] [OrderBot D]
  [OmegaCompletePartialOrder E] [OrderBot E]

/-- A strict continuous algebra morphism commutes with interpretation. -/
theorem denote_fusion (ret : α → D) (alg : ContinuousAlgebra P D)
    (target : ContinuousAlgebra P E) (f : D →𝒄 E) (hbot : f ⊥ = ⊥)
    (halg : ∀ a k, f (alg a k) = target a (fun b => f (k b))) (tree : Resumption P α) :
    f (denote ret alg tree) = denote (fun a => f (ret a)) target tree := by
  let post : (Resumption P α → D) →𝒄 (Resumption P α → E) := .ofFun fun meaning t => f (meaning t)
  have hstrict : post ⊥ = ⊥ := funext fun _ => hbot
  have comm (meaning : Resumption P α → D) :
      post (domainStep ret alg meaning) =
        domainStep (fun a => f (ret a)) target (post meaning) := by
    funext t
    simp only [post, ContinuousHom.ofFun_apply, domainStep]
    rcases dest t with a | ⟨a, next⟩
    · rfl
    · exact halg a fun b => meaning (next b)
  exact congrFun ((domainStep ret alg).fix_fusion
    (domainStep (fun a => f (ret a)) target) post hstrict comm) tree

/-- Substitution is interpreted by assigning each source return its continuation's meaning. -/
theorem denote_bind (ret : β → D) (alg : ContinuousAlgebra P D)
    (tree : Resumption P α) (next : α → Resumption P β) :
    denote ret alg (bind tree next) = denote (fun a => denote ret alg (next a)) alg tree := by
  have upper (n : ℕ) (t : Resumption P α) : (domainStep ret alg).approximants n (bind t next) ≤
      denote (fun a => denote ret alg (next a)) alg t := by
    induction n generalizing t with
    | zero => exact bot_le
    | succ n ih =>
      rcases ht : dest t with a | ⟨a, children⟩
      · obtain rfl : t = pure a := eq_of_dest_eq ht
        rw [pure_bind, denote_pure]
        exact (domainStep ret alg).approximants_le_fix (n + 1) (next a)
      · obtain rfl : t = query a children := eq_of_dest_eq ht
        rw [bind_query, denote_query, ContinuousHom.approximants_succ]
        exact (alg a).monotone fun b => ih (children b)
  apply le_antisymm
  · change (ωSup (domainStep ret alg).approximants) (bind tree next) ≤ _
    exact ωSup_le _ _ (fun n => upper n tree)
  · refine denote_le _ alg (fun t => denote ret alg (bind t next)) (fun t => ?_) tree
    rw [denote_eq ret alg, dest_bind]
    rcases dest t with a | _
    · exact (denote_eq ret alg (next a)).le
    · exact le_rfl

end PFunctor.Resumption
