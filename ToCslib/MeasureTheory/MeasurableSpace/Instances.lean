/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Discrete measurable-space instances for bit vectors

In `Mathlib.MeasureTheory.MeasurableSpace.Instances`, Mathlib gives a selection of standard
countable types the discrete σ-algebra `⊤`, among them `Bool`, `ℕ`, `ℤ`, `ℚ`, `Fin n` and
`ZMod n`. `BitVec n` is not on that list, although sampling statements over fixed-width words
are phrased over it. This file gives `BitVec n` the discrete σ-algebra, with instances in the
style of the Mathlib file.

## Main definitions

* `BitVec.instMeasurableSpace`: the discrete σ-algebra on `BitVec n`.
* `BitVec.instMeasurableSingletonClass`, `BitVec.instDiscreteMeasurableSpace`: singletons, and
  hence all sets, are measurable.

## Implementation notes

The file gives no instance `[Finite α] → MeasurableSpace α := ⊤`. Such an instance would overlap
the concrete instances listed above and other σ-algebras chosen for finite types: finiteness
alone does not choose a measurable space. Once a type has a measurable space, Mathlib derives
`DiscreteMeasurableSpace α` from `Countable α` and `MeasurableSingletonClass α`. Each type opts
into the discrete structure separately, as in Mathlib. Continuous types keep their canonical Borel
structures.
-/

public section

-- upstream candidate

/-- `BitVec n` is finite, hence countable.

Mathlib derives `Fintype (BitVec n)` from `FinEnum (BitVec n)` (`Mathlib.Data.FinEnum`), which
this module does not import. The module states the `Finite` instance itself so that it stands
alone. Without `Countable` in scope, `MeasurableSingletonClass.toDiscreteMeasurableSpace` does
not apply, and the discrete structure below does not propagate to finite products and function types
with finite index, from which sampling statements over words are built. `Finite` is `Prop`-valued,
and this instance cannot conflict with any `Fintype` instance. -/
instance BitVec.instFinite (n : ℕ) : Finite (BitVec n) :=
  Finite.of_injective BitVec.toFin fun _ _ h => BitVec.toFin_inj.mp h

instance BitVec.instMeasurableSpace (n : ℕ) : MeasurableSpace (BitVec n) := ⊤

instance BitVec.instMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (BitVec n) := ⟨fun _ => trivial⟩

instance BitVec.instDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (BitVec n) := inferInstance
