/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import ToCslib.Order.Admissible

/-!
# Ordinary-import canaries for omega-CPO domains

Through ordinary imports, the discrete omega-CPO computes its suprema, in compiled code and by
`rfl`, and admissibility is closed under quantifying over a proposition.
-/

open OmegaCompletePartialOrder

/-- `DiscreteOrder`'s omega-CPO instance computes through an ordinary import. This compiled
supremum of a constant chain fails if the instance becomes `noncomputable`, and the `rfl` check
below fails if the supremum stops reducing to the chain's value. -/
example : DiscreteOrder ℕ := ωSup (⟨OrderHom.const ℕ ⟨3⟩⟩ : Chain (DiscreteOrder ℕ))

example : (ωSup (⟨OrderHom.const ℕ ⟨3⟩⟩ : Chain (DiscreteOrder ℕ))).value = 3 := rfl

/-- Admissibility is closed under quantifying over a proposition. This fails if the index of
`Admissible.forall` is narrowed from `Sort*` to `Type*`. -/
example (q : Prop) (p : q → DiscreteOrder ℕ → Prop) : Admissible (fun x => ∀ h : q, p h x) :=
  Admissible.forall fun h => admissible_discrete (p h)
