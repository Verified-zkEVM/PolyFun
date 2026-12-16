/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Do.Spec
public import PolyFun.Control.Monad.Support.WP

/-!
# Specifications for opaque programs under the demonic reading

Open `MonadAttach.DemonicSpec` when the base interpretation is `MonadAttach.toWPMonadDemonic`.
The low-priority rules expose a possible return value and its support hypothesis when a more
specific rule cannot step the program. For an optional or exceptional result, the two cases
supply the corresponding postconditions separately. The scope selects rules only.
-/

public section

open Std.WP

universe u v

namespace MonadAttach.DemonicSpec

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]
  {α ε : Type u}

attribute [local instance] MonadAttach.toWPMonadDemonic

/-- Every possible return value of the base computation satisfies the postcondition. -/
theorem ofSupport (x : m α) (post : α → Prop) {epost : EStack⟨⟩} :
    ⦃ ∀ a ∈ support x, post a ⦄ x ⦃ post; epost ⦄ :=
  (toWPMonadDemonic_triple_iff x _ post epost).mpr id

/-- A failure must meet the exception postcondition and every success the ordinary one. -/
theorem optionT {m : Type → Type v} [Monad m] [LawfulMonad m] [MonadAttach m]
    [LawfulMonadAttach m] {α : Type} (x : OptionT m α) (post : α → Prop)
    {epost : (Unit → Prop) × EStack⟨⟩} :
    ⦃ (none ∈ support x.run → epost.1 ()) ∧ (∀ a, some a ∈ support x.run → post a) ⦄
      x ⦃ post; epost ⦄ := by
  constructor
  rw [Std.WP.OptionT.wp_apply_eq]
  intro h
  apply (toWPMonadDemonic_wp x.run (Lean.Order.pushOption post epost.1) _).mpr
  rintro (_ | a) hx
  · exact h.1 hx
  · exact h.2 a hx

/-- Each possible error keeps its payload when checking the exception postcondition. -/
theorem exceptT (x : ExceptT ε m α) (post : α → Prop) {epost : (ε → Prop) × EStack⟨⟩} :
    ⦃ (∀ e, .error e ∈ support x.run → epost.1 e) ∧ (∀ a, .ok a ∈ support x.run → post a) ⦄
      x ⦃ post; epost ⦄ := by
  constructor
  rw [Std.WP.ExceptT.wp_apply_eq]
  intro h
  apply (toWPMonadDemonic_wp x.run (Lean.Order.pushExcept post epost.1) _).mpr
  rintro (e | a) hx
  · exact h.1 e hx
  · exact h.2 a hx

attribute [scoped spec low] ofSupport optionT exceptT

end MonadAttach.DemonicSpec
