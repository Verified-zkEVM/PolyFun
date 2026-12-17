/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import ToCslib.Logic.Equiv.SubtypeNe

/-!
# Complements of a point: regression tests

These examples evaluate the equivalences of `ToCslib.Logic.Equiv.SubtypeNe` at points of small
sum and sigma types.

Each example closed by `simp` fails when the lemma it needs loses its `simp` attribute. The
examples closed by `decide` fail when the forward map on a sigma type, or the map into the
complement, stops reducing on closed terms.
-/

public section

namespace PolyFunTest.SubtypeNe

/-! ## Sum types

A point of the same summand stays in the complement of the removed point, and a point of the
other summand is unchanged. -/

example :
    Equiv.subtypeNeInl (β := Bool) (0 : Fin 3) ⟨Sum.inl 2, by decide⟩ =
      Sum.inl ⟨2, by decide⟩ := by
  simp

example :
    Equiv.subtypeNeInl (0 : Fin 3) ⟨Sum.inr true, by decide⟩ = Sum.inr true := by
  simp

example :
    Equiv.subtypeNeInr (α := Fin 3) true ⟨Sum.inr false, by decide⟩ =
      Sum.inr ⟨false, by decide⟩ := by
  simp

example :
    Equiv.subtypeNeInr true ⟨Sum.inl (1 : Fin 3), by decide⟩ = Sum.inl 1 := by
  simp

/-! The inverses return to the summand they came from. -/

example :
    ((Equiv.subtypeNeInl (β := Bool) (0 : Fin 3)).symm (Sum.inl ⟨2, by decide⟩) :
      Fin 3 ⊕ Bool) = Sum.inl 2 := by
  simp

example :
    ((Equiv.subtypeNeInr (α := Fin 3) true).symm (Sum.inr ⟨false, by decide⟩) :
      Fin 3 ⊕ Bool) = Sum.inr false := by
  simp

/-! ## Sigma types

The family `fiber` has fibres of different sizes, so a point over one base point is not a point
over another. The removed point is `⟨1, 0⟩`. -/

/-- A family over `Fin 2` whose fibres have two and three elements. -/
abbrev fiber (i : Fin 2) : Type := Fin (i.val + 2)

/-! A point over the other base point lands on the left, with its fibre component unchanged.
A point over the same base point lands on the right. The forward map transports that point's
fibre component along the proof that the base points agree, and `decide` evaluates the
transport. -/

example :
    Equiv.subtypeNeSigmaMk (β := fiber) 1 (0 : Fin 3) ⟨⟨0, (1 : Fin 2)⟩, by decide⟩ =
      Sum.inl ⟨⟨0, by decide⟩, (1 : Fin 2)⟩ := by
  decide

example :
    Equiv.subtypeNeSigmaMk (β := fiber) 1 (0 : Fin 3) ⟨⟨1, (2 : Fin 3)⟩, by decide⟩ =
      Sum.inr ⟨(2 : Fin 3), by decide⟩ := by
  decide

/-! The map into the complement is the inverse of the equivalence, and `decide` evaluates it. -/

example :
    (Sigma.subtypeNeMkOfSum (β := fiber) 1 (0 : Fin 3) (Sum.inl ⟨⟨0, by decide⟩, (1 : Fin 2)⟩) :
      Σ i, fiber i) = ⟨0, (1 : Fin 2)⟩ := by
  decide

example :
    (Sigma.subtypeNeMkOfSum (β := fiber) 1 (0 : Fin 3) (Sum.inr ⟨(2 : Fin 3), by decide⟩) :
      Σ i, fiber i) = ⟨1, (2 : Fin 3)⟩ := by
  simp

example :
    (Sigma.subtypeNeMkOfSum (β := fiber) 1 (0 : Fin 3)
      (Sum.inl ⟨⟨0, by decide⟩, (1 : Fin 2)⟩) : Σ i, fiber i) = ⟨0, (1 : Fin 2)⟩ := by
  simp

example :
    ((Equiv.subtypeNeSigmaMk (β := fiber) 1 (0 : Fin 3)).symm
      (Sum.inr ⟨(2 : Fin 3), by decide⟩) : Σ i, fiber i) = ⟨1, (2 : Fin 3)⟩ := by
  simp

end PolyFunTest.SubtypeNe
