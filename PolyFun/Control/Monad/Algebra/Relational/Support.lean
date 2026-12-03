/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.Control.Monad.Algebra.Relational
public import PolyFun.Control.Monad.Support.WP

/-!
# Relational weakest preconditions from exact support

For two lawful monads with exact support, this file defines two `Prop`-valued relational monad
algebras that read a pair of programs through their sets of possible outputs:

* the **demonic** algebra requires the postcondition for every pair of possible outputs;
* the **angelic** algebra requires it for some pair of possible outputs.

Both algebras satisfy `MAlgRelOrdered.StrictBind`, and both are `MAlgRelOrdered.Anchored` to the
matching unary support readings `MonadAttach.toWPMonadDemonic` and
`MonadAttach.toWPMonadAngelic`, defined in `PolyFun/Control/Monad/Support/WP.lean`.

## Main definitions

- `MonadAttach.mAlgRelOrderedPropDemonic`: the demonic relational support algebra.
- `MonadAttach.mAlgRelOrderedPropAngelic`: the angelic relational support algebra.

## Main statements

- `MonadAttach.relWP_demonic_iff_forall_support`,
  `MonadAttach.relWP_angelic_iff_exists_support`: the two relational weakest preconditions in
  terms of `MonadAttach.support`.
- `MonadAttach.strictBind_mAlgRelOrderedPropDemonic`,
  `MonadAttach.strictBind_mAlgRelOrderedPropAngelic`: exact support makes each bind law an
  equality.
- `MonadAttach.anchored_mAlgRelOrderedPropDemonic`,
  `MonadAttach.anchored_mAlgRelOrderedPropAngelic`: each algebra is anchored to the matching
  unary reading.

## Implementation notes

The algebras are named definitions, not global instances. The demonic and angelic algebras have
the same instance head, and other relational semantics, such as couplings, may suit the same
monads. Install one with `attribute [local instance]`, together with the matching unary reading.
-/

@[expose] public section

universe v₁ v₂

namespace MonadAttach

open MAlgRelOrdered

variable {m₁ : Type → Type v₁} {m₂ : Type → Type v₂}
variable [Monad m₁] [Monad m₂] [LawfulMonad m₁] [LawfulMonad m₂]
variable [MonadAttach m₁] [MonadAttach m₂] [ExactMonadAttach m₁] [ExactMonadAttach m₂]

/-- The demonic relational support algebra: every possible left output and every possible
right output must satisfy the relational postcondition. -/
@[instance_reducible]
def mAlgRelOrderedPropDemonic : MAlgRelOrdered m₁ m₂ Prop where
  rwp x y post := AllOutputs (fun a => AllOutputs (post a) y) x
  rwp_pure _ _ _ := by simp
  rwp_mono hpost := by
    intro h a ha b hb
    exact hpost a b (h a ha b hb)
  rwp_bind_le x y f g post := by
    intro h c hc d hd
    obtain ⟨a, ha, hc⟩ := mem_support_bind.mp hc
    obtain ⟨b, hb, hd⟩ := mem_support_bind.mp hd
    exact h a ha b hb c hc d hd

/-- The angelic relational support algebra: some possible left/right output pair must
satisfy the relational postcondition. -/
@[instance_reducible]
def mAlgRelOrderedPropAngelic : MAlgRelOrdered m₁ m₂ Prop where
  rwp x y post := SomeOutput (fun a => SomeOutput (post a) y) x
  rwp_pure _ _ _ := by simp
  rwp_mono hpost := by
    rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨a, ha, b, hb, hpost a b hab⟩
  rwp_bind_le x y f g post := by
    rintro ⟨a, ha, b, hb, c, hc, d, hd, hcd⟩
    exact ⟨c, mem_support_bind.mpr ⟨a, ha, hc⟩,
      d, mem_support_bind.mpr ⟨b, hb, hd⟩, hcd⟩

section Demonic

attribute [local instance] mAlgRelOrderedPropDemonic toWPMonadDemonic

/-- Support characterization of the demonic relational weakest precondition. -/
theorem relWP_demonic_iff_forall_support {α β : Type} (x : m₁ α) (y : m₂ β)
    (post : α → β → Prop) :
    RelWP x y post ↔ ∀ a ∈ support x, ∀ b ∈ support y, post a b :=
  Iff.rfl

/-- Exact support makes the demonic relational bind law an equality. -/
theorem strictBind_mAlgRelOrderedPropDemonic : StrictBind m₁ m₂ Prop := by
  refine { rwp_bind := ?_ }
  intro α β γ δ x y f g post
  apply propext
  constructor
  · intro h c hc d hd
    obtain ⟨a, ha, hc⟩ := mem_support_bind.mp hc
    obtain ⟨b, hb, hd⟩ := mem_support_bind.mp hd
    exact h a ha b hb c hc d hd
  · intro h a ha b hb c hc d hd
    exact h c (mem_support_bind.mpr ⟨a, ha, hc⟩)
      d (mem_support_bind.mpr ⟨b, hb, hd⟩)

/-- The demonic relational support algebra is anchored to the demonic unary support
reading on both sides. -/
theorem anchored_mAlgRelOrderedPropDemonic : Anchored m₁ m₂ Prop := by
  refine { rwp_pure_left := ?_, rwp_pure_right := ?_ }
  · intro α β a y post
    apply propext
    rw [toWPMonadDemonic_wp]
    change AllOutputs (fun a' => AllOutputs (post a') y) (pure a : m₁ α) ↔ AllOutputs (post a) y
    rw [allOutputs_pure]
  · intro α β x b post
    apply propext
    rw [toWPMonadDemonic_wp]
    change AllOutputs (fun a => AllOutputs (post a) (pure b : m₂ β)) x ↔
      AllOutputs (fun a => post a b) x
    apply allOutputs_congr
    intro a
    exact allOutputs_pure (post a) b

end Demonic

section Angelic

attribute [local instance] mAlgRelOrderedPropAngelic toWPMonadAngelic

/-- Support characterization of the angelic relational weakest precondition. -/
theorem relWP_angelic_iff_exists_support {α β : Type} (x : m₁ α) (y : m₂ β)
    (post : α → β → Prop) :
    RelWP x y post ↔ ∃ a ∈ support x, ∃ b ∈ support y, post a b :=
  Iff.rfl

/-- Exact support makes the angelic relational bind law an equality. -/
theorem strictBind_mAlgRelOrderedPropAngelic : StrictBind m₁ m₂ Prop := by
  refine { rwp_bind := ?_ }
  intro α β γ δ x y f g post
  apply propext
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hcd⟩
    exact ⟨c, mem_support_bind.mpr ⟨a, ha, hc⟩,
      d, mem_support_bind.mpr ⟨b, hb, hd⟩, hcd⟩
  · rintro ⟨c, hc, d, hd, hcd⟩
    obtain ⟨a, ha, hc⟩ := mem_support_bind.mp hc
    obtain ⟨b, hb, hd⟩ := mem_support_bind.mp hd
    exact ⟨a, ha, b, hb, c, hc, d, hd, hcd⟩

/-- The angelic relational support algebra is anchored to the angelic unary support
reading on both sides. -/
theorem anchored_mAlgRelOrderedPropAngelic : Anchored m₁ m₂ Prop := by
  refine { rwp_pure_left := ?_, rwp_pure_right := ?_ }
  · intro α β a y post
    apply propext
    rw [toWPMonadAngelic_wp]
    change SomeOutput (fun a' => SomeOutput (post a') y) (pure a : m₁ α) ↔ SomeOutput (post a) y
    rw [someOutput_pure]
  · intro α β x b post
    apply propext
    rw [toWPMonadAngelic_wp]
    change SomeOutput (fun a => SomeOutput (post a) (pure b : m₂ β)) x ↔
      SomeOutput (fun a => post a b) x
    apply someOutput_congr
    intro a
    exact someOutput_pure (post a) b

end Angelic

end MonadAttach
