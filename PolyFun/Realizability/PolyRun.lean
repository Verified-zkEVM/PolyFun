/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Realizability.Basic
public import PolyFun.PFunctor.Dynamical.DynComputation.Charge
public import PolyFun.PFunctor.Dynamical.DynComputation.Iterate

/-!
# Polynomial runs of admissible machines

A `Realization C bd` constrains each step of a machine: its initialization, its one-step readout
and its transition are admissible in the step class `C`. It says nothing about how many steps a run
takes or how large the hidden state grows. `PolyRun C bd allows` adds both, as functions of the
input: every run whose answers satisfy `allows` returns within `rounds input` visible steps, and
every state reachable on such a run has encoded size at most `space input`. Both bounds are
polynomial in the encoded size of the input.

Sizes come from `StepClass.HasSize`, which also requires that admissible maps grow sizes at most
polynomially and that the size of a pair is polynomial in the sizes of its components. A bound on
the size of a reachable state therefore bounds, polynomially, the size of everything an admissible
step computes from it, such as the readout and the injections into sums and optional values.

A `PolyRun` is the certificate that a machine-level adequacy theorem consumes: the step maps give
the cost of one round, `rounds` the number of rounds, and `space` the state invariant that a
machine-level iteration rule needs. Every step of a `DynComputation` either returns or exposes a
query, so internal work between queries happens inside an admissible step map, or is exposed as a
query to a summand with a trivial answer (a silent step) and counted as a round.

For a machine that implements a program, the rounds can be read off the program. The machine
returns within `k` rounds along allowed answers exactly when the program makes at most `k` calls
on every allowed branch. That count is the unit-charge cost `FreeM.costUnder` over the allowed
answers (`DynComputation.Implements.resolvesInUnder_init_iff`, in
`PolyFun/PFunctor/Dynamical/DynComputation/Charge.lean`). `PolyRun.ofImplements` takes a bound on
that cost as its hypothesis on `rounds`. A run against a handler is then an iteration of one step.
If the handler does not distinguish continuations that agree on the allowed answers, `rounds input`
iterations of `DynComputation.stutterStep` from the initial state give the handled program
(`DynComputation.Implements.map_some_liftM_eq_iterateM`, in
`PolyFun/PFunctor/Dynamical/DynComputation/Iterate.lean`). Every state that this iteration can
produce is reachable by allowed answers (`DynComputation.exists_iterateM_stutterStep_eq_val_map`),
so `space_le` bounds its size.

The answer relation restricts the runs a bound must cover. A machine-level theorem instantiates it
with the answers its handler can give, so that a disallowed answer does not have to fit the bound.
Where `allows` admits no answer to a query, the bounds hold vacuously beyond it, so that handler's
answers must always exist.

## Main definitions

* `PFunctor.StepClass.HasSize`: the encoded size of a represented value, polynomial along
  admissible maps and in the components of a pair.
* `PFunctor.StepClass.IsPolyBounded`: a bound polynomial in the encoded size of the argument.
* `PFunctor.DynSystem.DynComputation.PolyRun`: a realization with polynomially many rounds and
  polynomially bounded state on every allowed run.
* `PFunctor.DynSystem.DynComputation.PolyRun.ofImplements`: a polynomial run whose rounds bound
  the unit-charge cost of an implemented program.

## Main statements

* `PFunctor.StepClass.Hom.isPolyBounded_size`: an admissible map grows sizes polynomially.
* `PFunctor.StepClass.isPolyBounded_size_inl`, `PFunctor.StepClass.isPolyBounded_size_inr`,
  `PFunctor.StepClass.isPolyBounded_size_some`: the injections into sums and optional values grow
  sizes polynomially.
-/

@[expose] public section

universe u v

namespace PFunctor

namespace StepClass

/-- A step class that measures represented values: `size a x` is the encoded size of `x` under
the representation `a`.

Sizes are polynomial along admissible maps and in the components of a pair, so a bound on the
size of a value bounds the size of everything an admissible map computes from it. -/
class HasSize (C : StepClass.{u, v}) [C.HasProd] where
  /-- The encoded size of a value under a representation. -/
  size : {A : Type u} → C.Str A → A → ℕ
  /-- An admissible map's output has size polynomial in the size of its input. -/
  size_hom : ∀ {A B : Type u} {a : C.Str A} {b : C.Str B} {f : A → B}, C.Hom a b f →
    ∃ c d : ℕ, ∀ x, size b (f x) ≤ c * (size a x + 1) ^ d
  /-- A pair has size polynomial in the sizes of its components. -/
  size_prod_le : ∀ {A B : Type u} (a : C.Str A) (b : C.Str B),
    ∃ c d : ℕ, ∀ x y, size (HasProd.prod a b) (x, y) ≤ c * (size a x + size b y + 1) ^ d

/-- `f` is bounded by a polynomial in the encoded size of its argument under `a`. -/
def IsPolyBounded {C : StepClass.{u, v}} [C.HasProd] [C.HasSize] {A : Type u} (a : C.Str A)
    (f : A → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ x, f x ≤ c * (HasSize.size a x + 1) ^ d

variable {C : StepClass.{u, v}} [C.HasProd] [C.HasSize] {A B : Type u}

/-- The output size of an admissible map is polynomial in its input size. -/
theorem Hom.isPolyBounded_size {a : C.Str A} {b : C.Str B} {f : A → B} (h : C.Hom a b f) :
    IsPolyBounded a fun x => HasSize.size b (f x) :=
  HasSize.size_hom h

/-- The left injection into a sum grows sizes polynomially. -/
theorem isPolyBounded_size_inl [C.HasSum] (a : C.Str A) (b : C.Str B) :
    IsPolyBounded a fun x => HasSize.size (HasSum.sum a b) (Sum.inl x) :=
  (HasSum.inl_mem a b).isPolyBounded_size

/-- The right injection into a sum grows sizes polynomially. -/
theorem isPolyBounded_size_inr [C.HasSum] (a : C.Str A) (b : C.Str B) :
    IsPolyBounded b fun y => HasSize.size (HasSum.sum a b) (Sum.inr y) :=
  (HasSum.inr_mem a b).isPolyBounded_size

/-- Wrapping a present value grows sizes polynomially. -/
theorem isPolyBounded_size_some [C.HasOption] (a : C.Str A) :
    IsPolyBounded a fun x => HasSize.size (HasOption.option a) (some x) :=
  (HasOption.some_mem a).isPolyBounded_size

end StepClass

namespace DynSystem.DynComputation

variable {p : PFunctor.{u, u}} {α β : Type u} [DecidableEq p.A]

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

variable {C : StepClass.{u, v}} [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize]
  {bd : Boundary C p α β} {allows : ∀ position, p.B position → Prop}

/-- The polynomial run of a realization that implements `program`, whose rounds are a polynomial
bound on the program's calls. On every input, the unit-charge cost of `program input` over the
allowed answers must be at most `rounds input`; that cost counts the calls on the worst allowed
branch. The space fields are supplied directly. -/
def PolyRun.ofImplements (realization : Realization C bd) {program : α → FreeM p β}
    (himplements : realization.machine.Implements program) (rounds : α → ℕ)
    (rounds_poly : StepClass.IsPolyBounded bd.input rounds)
    (cost_le : ∀ input, FreeM.costUnder (fun _ => (1 : ℕ∞)) allows (program input) ≤ rounds input)
    (space : α → ℕ)
    (space_le : ∀ input reached,
      realization.machine.ReachableUnder allows (realization.machine.init input) reached →
        StepClass.HasSize.size realization.state reached ≤ space input)
    (space_poly : StepClass.IsPolyBounded bd.input space) : PolyRun C bd allows where
  toRealization := realization
  rounds := rounds
  resolves input := (himplements.resolvesInUnder_init_iff allows _ input).mpr (cost_le input)
  rounds_poly := rounds_poly
  space := space
  space_le := space_le
  space_poly := space_poly

end DynSystem.DynComputation

end PFunctor
