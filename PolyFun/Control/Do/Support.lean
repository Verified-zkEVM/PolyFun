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

`vcgen` stops at a program it cannot take apart, such as a variable. When the base interpretation is
`MonadAttach.toWPMonadDemonic`, the rules here step it by its support: the rest of the program gets
a possible return value and the hypothesis that it is one. There is a rule for the base monad and
one for each of core's transformers applied to it. For an optional or exceptional result, the two
cases supply the corresponding postconditions separately. A state or reader action contributes the
support of its run from the current state or environment.

## Implementation notes

The rules fit every program, so they are not registered. Pass one for the program it is meant for:
`vcgen [ofSupport x]`, or `vcgen [fun n => ofSupport (x n)]` for a family. A registered rule, or an
unapplied one, would also step the programs `vcgen` takes apart itself. Core unfolds a class method
such as `modify`, and a definition by cases on an unknown argument, below every priority that a
rule can have.

An opaque program under two or more transformers, such as one in `StateT σ (OptionT m)`, matches
none of the rules and needs a specification of its own.
-/

public section

open Std.WP

universe u v

namespace MonadAttach.DemonicSpec

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]
  {α ε σ ρ : Type u}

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

/-- From the current state, every possible value and final state satisfies the postcondition. -/
theorem stateT (x : StateT σ m α) (post : α → σ → Prop) {epost : EStack⟨⟩} :
    ⦃ fun s => ∀ r ∈ support (x.run s), post r.1 r.2 ⦄ x ⦃ post; epost ⦄ := by
  constructor
  intro s h
  rw [Std.WP.StateT.wp_apply_eq]
  exact (toWPMonadDemonic_wp (x.run s) (fun r => post r.1 r.2) epost).mpr h

/-- In the current environment, every possible value satisfies the postcondition. -/
theorem readerT (x : ReaderT ρ m α) (post : α → ρ → Prop) {epost : EStack⟨⟩} :
    ⦃ fun r => ∀ a ∈ support (x.run r), post a r ⦄ x ⦃ post; epost ⦄ := by
  constructor
  intro r h
  rw [Std.WP.ReaderT.wp_apply_eq]
  exact (toWPMonadDemonic_wp (x.run r) (fun a => post a r) epost).mpr h

end MonadAttach.DemonicSpec
