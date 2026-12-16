/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Display.Marks

/-!
# Marks on directions through ordinary imports

The bodies of `PFunctor.Display.unmarked`, `PFunctor.Display.ofMarks`,
`PFunctor.Display.andThen` and the named displays are public, because the types of positions and
directions depend on what they compute. These examples state those types, and the positions of
the equivalences with the derivative, by `rfl`. Each fails if a body it names is hidden. With
the body of `single`, `unmarked` or `andThen` hidden the module itself does not build.
-/

universe uA uB uC uD uC' uD'

namespace PolyFunTest.ModuleAPI.DisplayMarks

open PFunctor PFunctor.Display

variable {P : PFunctor.{uA, uB}}

example (S : Display.{uA, uB, uC, uD} P) (x : Σ a, S.position a) :
    (unmarked S).B x = {b : P.B x.1 // IsEmpty (S.direction x.1 x.2 b)} :=
  rfl

example (a : P.A) : (single P).position a = P.B a :=
  rfl

example (a : P.A) (c b : P.B a) : (single P).direction a c b = PLift (b = c) :=
  rfl

example (a : P.A) : (atMostOne P).position a = Option (P.B a) :=
  rfl

example (a : P.A) (b : P.B a) : (all P).direction a ⟨⟩ b = PUnit :=
  rfl

example (k : P.A → ℕ) (a : P.A) :
    (subsetsOfCard k).position a = {s : Finset (P.B a) // s.card = k a} :=
  rfl

example (a : P.A) : (sample P).position a = (Σ n : ℕ, Fin n → P.B a) :=
  rfl

example (S : Display.{uA, uB, uC, uD} P) (T : Display.{max uA uC, uB, uC', uD'} (unmarked S))
    (a : P.A) : (andThen S T).position a = (Σ c : S.position a, T.position ⟨a, c⟩) :=
  rfl

/-- The unmarked half of one mark has the positions of the derivative. -/
example : (unmarked (single P)).A = (derivative P).A :=
  rfl

example (i : P.Idx) : (unmarkedSingleEquiv P).equivA i = i :=
  rfl

/-- The equivalence with the second derivative computes through its three steps. -/
example (a : P.A) (first : P.B a) (second : (unmarked (single P)).B ⟨a, first⟩) :
    ((unmarkedTwoOrderedEquiv P).equivA ⟨a, ⟨first, second⟩⟩).1 = ⟨a, first⟩ :=
  rfl

end PolyFunTest.ModuleAPI.DisplayMarks
