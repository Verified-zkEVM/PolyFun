/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.WP.Selected

/-!
# Selected trees through ordinary imports

`PFunctor.Display.Selected` is a reducible abbreviation, and the bodies of its leaves and of
`PFunctor.Display.toOpSpec` are public. The first examples state the type of a selected tree at a
leaf and at a node, the leaves at each, and the specification of a display, by `rfl`. The
example for `toOpSpec` fails if its body is hidden, and the first example fails if `Selected` is
a definition that is not reducible. With the body of `Selected.Leaf` hidden the module itself
does not build.

The last examples use the equivalence for `FreeM.bind` and the game reading in the monadic
spelling of a consumer whose programs and results live in `Type`.
-/

universe uA uB uC uD uF v

namespace PolyFunTest.ModuleAPI.DisplaySelected

open PFunctor PFunctor.Display PFunctor.FreeM

/-! ## Public bodies -/

section Bodies

variable {P : PFunctor.{uA, uB}} {α : Type v} (S : Display.{uA, uB, uC, uD} P)
  (F : α → Type uF)

/-- `Selected` unfolds at reducible transparency to the displayed program it abbreviates. -/
example (t : FreeM P α) : Selected S F t = FreeM.Displayed (S.toDisplayedAlgebra F) t := by
  with_reducible rfl

example (x : α) : Selected S F (FreeM.pure x : FreeM P α) = ULift.{max uC uB uD} (F x) :=
  rfl

example (a : P.A) (rest : P.B a → FreeM P α) :
    Selected S F (FreeM.liftBind a rest) =
      (Σ c : S.position a, (b : P.B a) → S.direction a c b → Selected S F (rest b)) :=
  rfl

example (x : α) (s : Selected S F (FreeM.pure x : FreeM P α)) :
    Selected.Leaf S F (FreeM.pure x) s = PUnit :=
  rfl

example (a : P.A) (rest : P.B a → FreeM P α) (c : S.position a)
    (k : (b : P.B a) → S.direction a c b → Selected S F (rest b)) :
    Selected.Leaf S F (FreeM.liftBind a rest) ⟨c, k⟩ =
      (Σ b : P.B a, Σ d : S.direction a c b, Selected.Leaf S F (rest b) (k b d)) :=
  rfl

example (a : P.A) (k : P.B a → Prop) :
    S.toOpSpec a k = ∃ c : S.position a, ∀ b, Nonempty (S.direction a c b) → k b :=
  rfl

end Bodies

/-! ## Monadic spelling -/

section Monadic

variable {P : PFunctor.{0, 0}} {α β : Type} (S : Display.{0, 0, 0, 0} P)

example (G : β → Type) (t : FreeM P α) (g : α → FreeM P β) :
    Selected S G (t >>= g) ≃ Selected S (fun x => Selected S G (g x)) t :=
  Selected.bindEquiv S G g t

example (post : β → Prop) (t : FreeM P α) (g : α → FreeM P β) :
    (do let x ← t; g x).wpFold S.toOpSpec post ↔
      Nonempty (Selected S (fun x => Selected S (fun y => PLift (post y)) (g x)) t) :=
  (wpFold_toOpSpec_iff S post (t >>= g)).trans
    (Selected.bindEquiv S (fun y => PLift (post y)) g t).nonempty_congr

end Monadic

end PolyFunTest.ModuleAPI.DisplaySelected
