/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Realizability.Basic

/-!
# Polynomial runs of admissible machines

A `Realization C bd` constrains each step of a machine: its initialization, its one-step readout
and its transition are admissible in the step class `C`. It says nothing about how many steps a run
takes or how large the hidden state grows. `PolyRun C bd allows` adds both, as functions of the
input: every run whose answers satisfy `allows` returns within `rounds input` visible steps, and
every state reachable on such a run has encoded size at most `space input`. Both bounds are
polynomial in the encoded size of the input.

A `PolyRun` is the certificate that a machine-level adequacy theorem consumes: the step maps give
the cost of one round, `rounds` the number of rounds, and `space` the state invariant that a
machine-level iteration rule needs. Every step of a `DynComputation` either returns or exposes a
query, so internal work between queries happens inside an admissible step map, or is exposed as a
query to a summand with a trivial answer (a silent step) and counted as a round.

The answer relation restricts the runs a bound must cover. A machine-level theorem instantiates it
with the answers its handler can give, so that a disallowed answer does not have to fit the bound.
Where `allows` admits no answer to a query, the bounds hold vacuously beyond it, so that handler's
answers must always exist.

## Main definitions

* `PFunctor.StepClass.HasSize`: the encoded size of a represented value.
* `PFunctor.StepClass.IsPolyBounded`: a bound polynomial in the encoded size of the argument.
* `PFunctor.DynSystem.DynComputation.ReachableUnder`: the states reachable by allowed answers.
* `PFunctor.DynSystem.DynComputation.PolyRun`: a realization with polynomially many rounds and
  polynomially bounded state on every allowed run.
-/

@[expose] public section

universe u v

namespace PFunctor

namespace StepClass

/-- A step class that measures represented values: `size a x` is the encoded size of `x` under
the representation `a`. -/
class HasSize (C : StepClass.{u, v}) where
  /-- The encoded size of a value under a representation. -/
  size : {A : Type u} → C.Str A → A → ℕ

/-- `f` is bounded by a polynomial in the encoded size of its argument under `a`. -/
def IsPolyBounded {C : StepClass.{u, v}} [C.HasSize] {A : Type u} (a : C.Str A)
    (f : A → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ x, f x ≤ c * (HasSize.size a x + 1) ^ d

end StepClass

namespace DynSystem.DynComputation

variable {p : PFunctor.{u, u}} {α β : Type u}

/-- `M.ReachableUnder allows source target`: answering the queries exposed from `source` by
answers that `allows` accepts can lead to `target`. -/
inductive ReachableUnder (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) : M.State → M.State → Prop
  /-- Every state reaches itself. -/
  | refl (state : M.State) : ReachableUnder M allows state state
  /-- An allowed answer to an exposed query continues the run. -/
  | step {source target : M.State} {position : p.A} {next : p.B position → M.State}
      (hview : M.view source = Sum.inr ⟨position, next⟩) (direction : p.B position)
      (hallows : allows position direction)
      (hreach : ReachableUnder M allows (next direction) target) :
      ReachableUnder M allows source target

variable [DecidableEq p.A]

/-- A realization whose allowed runs take polynomially many rounds in polynomially bounded state.

`rounds` and `space` are explicit functions of the input, so a bound computed from a program's
cost can be recorded exactly; `rounds_poly` and `space_poly` say they are polynomial in the
encoded size of the input. -/
structure PolyRun (C : StepClass.{u, v}) [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize]
    (bd : Boundary C p α β) (allows : ∀ position, p.B position → Prop)
    extends Realization C bd where
  /-- The number of visible steps within which every allowed run returns. -/
  rounds : α → ℕ
  /-- Every allowed run from an initial state returns within `rounds`. -/
  resolves : ∀ input, machine.ResolvesInUnder allows (rounds input) (machine.init input)
  /-- The round bound is polynomial in the encoded input size. -/
  rounds_poly : StepClass.IsPolyBounded bd.input rounds
  /-- The encoded size bound on the hidden state. -/
  space : α → ℕ
  /-- Every state reachable by allowed answers fits the space bound. -/
  space_le : ∀ input reached, machine.ReachableUnder allows (machine.init input) reached →
    StepClass.HasSize.size state reached ≤ space input
  /-- The space bound is polynomial in the encoded input size. -/
  space_poly : StepClass.IsPolyBounded bd.input space

end DynSystem.DynComputation

end PFunctor
