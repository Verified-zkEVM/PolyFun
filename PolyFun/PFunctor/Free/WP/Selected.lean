/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Display.Selected
public import PolyFun.PFunctor.Free.WP

/-!
# The game reading of a display

A display `S` over `P` gives a specification of each operation on the carrier `Prop`: some
configuration all of whose marked directions continue. This is `PFunctor.Display.toOpSpec S`.
Folding it over a program with `PFunctor.FreeM.wpFold` says that a selected tree of `S` exists
whose leaves all satisfy the postcondition (`PFunctor.FreeM.wpFold_toOpSpec_iff`).

The four specifications of `PolyFun/PFunctor/Free/WP.lean` on `Prop` are instances.
`OpSpec.angelic` is the display with one mark and `OpSpec.demonic` is the display with every
direction marked. Their forms restricted to admitted directions mark one admitted direction, and
every admitted direction.

## Main definitions

* `PFunctor.Display.toOpSpec`: the specification of a display on `Prop`.

## Main statements

* `PFunctor.FreeM.wpFold_toOpSpec_iff`: the fold holds exactly when a selected tree exists whose
  leaf values prove the postcondition.
* `PFunctor.FreeM.wpFold_toOpSpec_iff_exists_forall_leaf`: the fold holds exactly when a selected
  tree exists such that the path of each leaf has an output that satisfies the postcondition.
* `PFunctor.Display.toOpSpec_single`, `PFunctor.Display.toOpSpec_all`,
  `PFunctor.Display.toOpSpec_ofMarks_subtype`, `PFunctor.Display.toOpSpec_ofMarks_punit`: the
  angelic and demonic specifications and their restricted forms.
-/

@[expose] public section

universe uA uB uC uD v

namespace PFunctor

namespace Display

variable {P : PFunctor.{uA, uB}}

/-- The specification of a display on `Prop`: some configuration all of whose marked directions
continue. -/
def toOpSpec (S : Display.{uA, uB, uC, uD} P) : OpSpec P Prop :=
  fun a k => ∃ c : S.position a, ∀ b, Nonempty (S.direction a c b) → k b

/-- A call holds exactly when the directions that continue contain every marked direction of
some configuration. -/
theorem toOpSpec_apply_iff (S : Display.{uA, uB, uC, uD} P) (a : P.A) (k : P.B a → Prop) :
    S.toOpSpec a k ↔ S.ContainsMarked a {b | k b} :=
  Iff.rfl

theorem toOpSpec_mono (S : Display.{uA, uB, uC, uD} P) : S.toOpSpec.Monotone :=
  fun _ _ _ h => fun ⟨c, hc⟩ => ⟨c, fun b hb => h b (hc b hb)⟩

/-- One mark is the angelic specification. -/
theorem toOpSpec_single (P : PFunctor.{uA, uB}) : (single P).toOpSpec = OpSpec.angelic P :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨c, h⟩ => ⟨c, h c ⟨⟨rfl⟩⟩⟩, fun ⟨c, h⟩ => ⟨c, fun _ ⟨⟨e⟩⟩ => e ▸ h⟩⟩

/-- Every direction marked is the demonic specification. -/
theorem toOpSpec_all (P : PFunctor.{uA, uB}) : (all P).toOpSpec = OpSpec.demonic P :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨_, h⟩ b => h b ⟨⟨⟩⟩, fun h => ⟨⟨⟩, fun b _ => h b⟩⟩

/-- One mark on an admitted direction is the angelic specification restricted to admitted
directions. -/
theorem toOpSpec_ofMarks_subtype (allows : (a : P.A) → P.B a → Prop) :
    (ofMarks (fun a => {b : P.B a // allows a b}) fun _ c b => b = c.val).toOpSpec =
      OpSpec.angelicUnder allows :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨c, h⟩ => ⟨c.val, c.property, h c.val ⟨⟨rfl⟩⟩⟩,
      fun ⟨b, hb, h⟩ => ⟨⟨b, hb⟩, fun _ ⟨⟨e⟩⟩ => e ▸ h⟩⟩

/-- Every admitted direction marked is the demonic specification restricted to admitted
directions. -/
theorem toOpSpec_ofMarks_punit (allows : (a : P.A) → P.B a → Prop) :
    (ofMarks (fun _ : P.A => PUnit.{1}) fun a _ b => allows a b).toOpSpec =
      OpSpec.demonicUnder allows :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨_, h⟩ b hb => h b ⟨⟨hb⟩⟩, fun h => ⟨⟨⟩, fun b ⟨⟨hb⟩⟩ => h b hb⟩⟩

end Display

namespace FreeM

open Display

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-- The game reading holds exactly when a selected tree exists whose leaf values prove the
postcondition. -/
theorem wpFold_toOpSpec_iff (S : Display.{uA, uB, uC, uD} P) (post : α → Prop)
    (t : FreeM P α) :
    t.wpFold S.toOpSpec post ↔ Nonempty (Selected S (fun x => PLift (post x)) t) := by
  induction t with
  | pure x => exact ⟨fun h => ⟨⟨⟨h⟩⟩⟩, fun ⟨s⟩ => s.down.down⟩
  | lift_bind a r ih =>
    constructor
    · rintro ⟨c, h⟩
      exact ⟨⟨c, fun b d => Classical.choice ((ih b).1 (h b ⟨d⟩))⟩⟩
    · rintro ⟨⟨c, k⟩⟩
      exact ⟨c, fun b ⟨d⟩ => (ih b).2 ⟨k b d⟩⟩

/-- The game reading holds exactly when a selected tree exists such that the path of each leaf
has an output that satisfies the postcondition. -/
theorem wpFold_toOpSpec_iff_exists_forall_leaf (S : Display.{uA, uB, uC, uD} P)
    (post : α → Prop) (t : FreeM P α) :
    t.wpFold S.toOpSpec post ↔
      ∃ s : Selected S (fun _ : α => PUnit.{1}) t,
        ∀ l : Selected.Leaf S _ t s, post (output t (Selected.Leaf.path S _ t s l)) := by
  induction t with
  | pure x => exact ⟨fun h => ⟨⟨⟨⟩⟩, fun _ => h⟩, fun ⟨_, h⟩ => h ⟨⟩⟩
  | lift_bind a r ih =>
    constructor
    · rintro ⟨c, h⟩
      choose k hk using fun (x : Σ b, S.direction a c b) => (ih x.1).1 (h x.1 ⟨x.2⟩)
      exact ⟨⟨c, fun b d => k ⟨b, d⟩⟩, fun ⟨b, d, l⟩ => hk ⟨b, d⟩ l⟩
    · rintro ⟨⟨c, k⟩, h⟩
      exact ⟨c, fun b ⟨d⟩ => (ih b).2 ⟨k b d, fun l => h ⟨b, d, l⟩⟩⟩

end FreeM

end PFunctor
