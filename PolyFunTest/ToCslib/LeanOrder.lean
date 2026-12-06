/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import ToCslib.Order.LeanOrder
public import Std.Internal.Order.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.SetNotation

/-!
# Canaries for the order bridge

Mathlib complete lattices instantiate core's `Lean.Order.CompleteLattice`, the bridged relation
is Mathlib's `≤` definitionally, and core's indexed infima and suprema are Mathlib's for families
indexed by a proposition.

Core ships its own `Lean.Order` instances on `Prop` (`Std.Internal.Order.Basic`, scoped
there and re-scoped under `Std.WP`) and on function types (`Init.Internal.Order.Basic`); the
bridged Mathlib instances must compute the same order relation and the same suprema
definitionally, so that lemmas stated over either route apply to goals stated over the other.
When the core instances are in scope they win instance search over the low-priority bridge, and
a WP-facing module that does not `open Std.WP` reasons through the bridge instead; the diamond
canaries pin that both routes agree.
-/

open Lean.Order

/-! ## Mathlib lattices through the bridge -/

/-- At `Nat → ℕ∞`, where the leaf order exists only through the bridge, core's function-space
lattice and the bridge's lattice agree at instance transparency, where instance search and `simp`
unify. -/
example : (inferInstance : Lean.Order.CompleteLattice (Nat → ℕ∞)) =
    (instCompleteLatticeOfMathlib : Lean.Order.CompleteLattice (Nat → ℕ∞)) := by
  with_reducible_and_instances rfl

/-! ## Diamonds with core's instances -/

section Diamonds

open scoped Std.Internal.Order

/-- With the core instances open, `⊑` on `Prop` is core's instance. -/
example : (inferInstance : Lean.Order.PartialOrder Prop) =
    Std.Internal.Order.instPartialOrderProp := by
  with_reducible rfl

/-- Both `Prop` orders are the same relation. -/
example : @PartialOrder.rel Prop Std.Internal.Order.instPartialOrderProp =
    @PartialOrder.rel Prop instPartialOrderOfMathlib := rfl

/-- Both `Prop` suprema are the same predicate: "some element of the set is true". -/
example (c : Prop → Prop) :
    @Lean.Order.CompleteLattice.sup Prop Std.Internal.Order.instCompleteLatticeProp c =
      @Lean.Order.CompleteLattice.sup Prop instCompleteLatticeOfMathlib c := rfl

/-- Core's function-space instance is the pointwise order. -/
example (f g : Nat → Prop) : (f ⊑ g) = ∀ n, f n → g n := rfl

/-- The bridged Mathlib instance on functions is the pointwise order too. -/
example (f g : Nat → Prop) :
    (@PartialOrder.rel (Nat → Prop) instPartialOrderOfMathlib f g) = ∀ n, f n → g n := rfl

/-- The two complete lattices on the order dual agree at instance transparency. -/
example : (instCompleteLatticeOrderDual : Lean.Order.CompleteLattice (Nat → Prop)ᵒᵈ) =
    (instCompleteLatticeOfMathlib : Lean.Order.CompleteLattice (Nat → Prop)ᵒᵈ) := by
  with_reducible_and_instances rfl

end Diamonds

example (p : Prop) (f : p → ℕ∞) : Lean.Order.iInf f = _root_.iInf f :=
  LeanOrder.iInf_eq_iInf f

example (p : Prop) (f : p → ℕ∞) : Lean.Order.iSup f = _root_.iSup f :=
  LeanOrder.iSup_eq_iSup f
