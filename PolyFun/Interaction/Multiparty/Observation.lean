/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Lattice

public import PolyFun.Interaction.Basic.TypeTree

/-!
# Observations: the information lattice of a single move

An observation of a move space `X` says what a participant learns about the move at a node: an
observation function `X → Obs` packaged with its codomain, `Observation X = Σ Obs : Type u,
X → Obs`. Surjectivity is not required. Observations are ordered by informativeness, from low to
high:

* `Observation.bot X = ⟨PUnit, fun _ => PUnit.unit⟩` is the bottom: no information, the coarsest
  partition, with one class.
* `Observation.top X = ⟨X, id⟩` is the top: full information, the finest partition, into
  singletons.
* `Observation.Refines k₁ k₂` (written `k₁ ≤ k₂`) means that `k₁` reveals no more than `k₂`: the
  projection of `k₁` factors through that of `k₂`.
* `Observation.combine k₁ k₂` is the join: the product of both kernels, which records what is
  learned by observing through `k₁` and `k₂` together.
* `Observation.postcomp k f` composes the projection of `k` with `f`, which gives a kernel that
  refines `k` (a downgrade).

`Observation.Action k m Cont` is the most general local node type of a kernel: the participant
commits to a family of continuations for each observation `o : k.1`. The four-mode refinement
`ViewMode`, whose node types reduce by `rfl`, is in `PolyFun/Interaction/Multiparty/Core.lean`.
This file only has the universal form.

## Main definitions

* `Interaction.Multiparty.Observation`: an observation function together with its codomain.
* `Interaction.Multiparty.Observation.top`, `Interaction.Multiparty.Observation.bot`: full and no
  information.
* `Interaction.Multiparty.Observation.Refines`: the first observation reveals no more than the
  second.
* `Interaction.Multiparty.Observation.combine`: the join of two observations, for example the view
  of a coalition of two parties.
* `Interaction.Multiparty.Observation.postcomp`: a coarser observation, obtained by composing with
  a map on observations.
* `Interaction.Multiparty.Observation.Action`: the local node type of a participant with a given
  observation.
* `Interaction.Multiparty.Observation.basePFunctor`: the polynomial whose index type is
  `Observation X`.

## Main statements

* `Interaction.Multiparty.Observation.bot_refines`,
  `Interaction.Multiparty.Observation.refines_top`: `bot` is least and `top` is greatest.
* `Interaction.Multiparty.Observation.refines_combine_left`,
  `Interaction.Multiparty.Observation.refines_combine_right`,
  `Interaction.Multiparty.Observation.combine_refines_of`: `combine` is a least upper bound.
* `Interaction.Multiparty.Observation.postcomp_refines`: `postcomp` refines the original kernel.

## Implementation notes

`Observation` is built on the polynomial-functor library in `PolyFun/PFunctor`, in the same way
that `Interaction.TypeTree` is built from `TypeTree.basePFunctor`:

```
Observation X := PFunctor.Idx (Observation.basePFunctor X)
```

where `Observation.basePFunctor X : PFunctor.{u+1, u}` has positions `Type u` (one position per
observation codomain) and child family `Obs ↦ X → Obs` (the projections from `X` into that
codomain). An observation of `X` is thus an element, in the sense of `PFunctor.Idx`, of this
polynomial: a chosen codomain `Obs` together with a projection `X → Obs`. The form
`Σ Obs : Type u, X → Obs` holds definitionally because `PFunctor.Idx P` unfolds to `Σ a, P.B a`.

The named operations are also available through Mathlib's order classes, which makes standard
notation work on `Observation X`:

* `(⊤ : Observation X) = Observation.top X` through `Top`;
* `(⊥ : Observation X) = Observation.bot X` through `Bot`;
* `k₁ ≤ k₂` is `k₁.Refines k₂` through `LE` and `Preorder`;
* `bot_le` and `le_top` come from the `OrderBot` and `OrderTop` instances;
* `k₁ ⊔ k₂ = Observation.combine k₁ k₂` through `Max`.

`Refines` is only a preorder, not a partial order: two observations may refine each other through
different bijections of their codomains (for example `⟨X × Y, _⟩` and `⟨Y × X, _⟩`). For that
reason the file declares no `SemilatticeSup`, which would require antisymmetry, and states the
join laws of `combine` as named lemmas. Mathlib's instances for functions then give the same
notation pointwise on per-party observation profiles `Party → Observation X` (see
`PolyFun/Interaction/Multiparty/ObservationProfile.lean`).

The dual meet, the coarsest kernel that both kernels refine, would require quotienting `X` by the
joint indistinguishability relation. This file does not define it.

## References

Related uses of observation functions:

* Halpern-Vardi epistemic logic ("Reasoning About Knowledge"): an agent's observation is a
  projection from global state to local indistinguishability classes;
* Goguen-Meseguer noninterference and Sabelfeld-Myers information flow: per-level projection of
  observable outputs;
* Honda-Yoshida-Carbone multiparty session types and Cruz-Filipe-Montesi endpoint projection:
  projection of a global type or global play to the local view of one role.
-/

public section

universe u v

namespace Interaction
namespace Multiparty

namespace Observation

/-- The polynomial functor whose index type is `Multiparty.Observation X`:
positions are observation codomains `Type u`, and the child family at a
position `Obs : Type u` is the type of projections `X → Obs`.

Following the convention established by `Interaction.TypeTree.basePFunctor`,
this exposes `Observation X` as the index type
`PFunctor.Idx (basePFunctor X) = Σ Obs : Type u, X → Obs` of a specific
polynomial functor: the universal "observations of `X`" container. An
element of the polynomial is precisely a chosen codomain together with a
projection from `X` into it. -/
@[expose, reducible]
def basePFunctor (X : Type u) : PFunctor.{u + 1, u} where
  A := Type u
  B := (X → ·)

end Observation

/--
`Observation X` is the polynomial-element form of a local view at a node
whose move space is `X`: an observation function `toObs : X → Obs`
packaged with its codomain `Obs`, with no surjectivity requirement.

It is **definitionally** the index type of `Observation.basePFunctor X`:
`Observation X = PFunctor.Idx (basePFunctor X) = Σ Obs : Type u, X → Obs`,
mirroring the pattern by which `Interaction.TypeTree` is defined as
`PFunctor.FreeM TypeTree.basePFunctor PUnit`. The `Σ`-pair literal
`⟨Obs, π⟩` works directly as a constructor, and the projections `k.1` /
`k.2` recover the codomain and projection.

This is the maximally general "what does a participant see" primitive. It
is the carrier of the information lattice (see `Observation.top`,
`Observation.bot`, `Observation.Refines`, `Observation.combine`).

Operationally specialized observations with simpler `Action` shapes live in
`Multiparty/Core.lean` as the four-constructor `ViewMode` type; every
`ViewMode` collapses to an `Observation` via `ViewMode.toObservation`, and
every `Observation` lifts back into `ViewMode` via `Observation.toViewMode`
(equivalently, the universal `ViewMode.react` constructor).
-/
abbrev Observation (X : Type u) : Type (u + 1) :=
  PFunctor.Idx (Observation.basePFunctor X)

namespace Observation

variable {X : Type u}

/--
`Observation.top X = ⟨X, id⟩` is the **top** of the information lattice on
`X`: the identity projection, recording the entire move.

Every `Observation X` refines `Observation.top X`.
-/
@[expose]
protected def top (X : Type u) : Observation X := ⟨X, id⟩

/--
`Observation.bot X = ⟨PUnit, fun _ => PUnit.unit⟩` is the **bottom** of the
information lattice on `X`: the constant projection to a singleton, recording
nothing about the move.

`Observation.bot X` refines every `Observation X`.
-/
protected def bot (X : Type u) : Observation X := ⟨PUnit, fun _ => PUnit.unit⟩

/--
`Observation.Refines k₁ k₂` (read "`k₁` refines `k₂`") holds when `k₁` is no
more revealing than `k₂`: the projection of `k₁` factors through that of
`k₂`.

Consequently, moves indistinguishable under `k₂` are also indistinguishable
under `k₁`. The factor must be defined on the entire codomain of `k₂`,
including observations outside its image. In this ordering,
`Observation.bot` is least and `Observation.top` is greatest.
-/
@[expose]
def Refines (k₁ k₂ : Observation X) : Prop :=
  ∃ f : k₂.1 → k₁.1, ∀ x, k₁.2 x = f (k₂.2 x)

/-- Observation refinement holds exactly when the first observation factors
through the second by an explicit map. -/
theorem refines_iff {k₁ k₂ : Observation X} :
    k₁.Refines k₂ ↔ ∃ f : k₂.1 → k₁.1, ∀ x, k₁.2 x = f (k₂.2 x) :=
  Iff.rfl

@[refl] theorem Refines.refl (k : Observation X) : k.Refines k :=
  ⟨id, fun _ => rfl⟩

theorem Refines.trans {k₁ k₂ k₃ : Observation X} (h₁₂ : k₁.Refines k₂)
    (h₂₃ : k₂.Refines k₃) : k₁.Refines k₃ := by
  obtain ⟨f, hf⟩ := h₁₂
  obtain ⟨g, hg⟩ := h₂₃
  exact ⟨f ∘ g, fun x => (hf x).trans (congrArg f (hg x))⟩

/-- The bottom kernel refines every kernel: zero information is no more
revealing than any kernel. -/
theorem bot_refines (k : Observation X) : (Observation.bot X).Refines k :=
  ⟨fun _ => PUnit.unit, fun _ => rfl⟩

/-- Every kernel refines the top kernel: any kernel is no more revealing
than the identity projection. -/
theorem refines_top (k : Observation X) : k.Refines (Observation.top X) :=
  ⟨k.2, fun _ => rfl⟩

/--
`Observation.combine k₁ k₂` is the **join** in the information lattice: the
Σ-product of both kernels' observations.

It is the canonical way to combine two parties' views into a coalition view,
and the universal kernel that records what is learned by jointly observing
through `k₁` and `k₂`. Since `Refines` orders by informativeness,
`combine k₁ k₂` carries at least as much information as either factor.
-/
def combine (k₁ k₂ : Observation X) : Observation X :=
  ⟨k₁.1 × k₂.1, fun x => (k₁.2 x, k₂.2 x)⟩

/-- The left factor refines the join: `combine k₁ k₂` reveals at least as much as `k₁`. -/
theorem refines_combine_left (k₁ k₂ : Observation X) : k₁.Refines (combine k₁ k₂) :=
  ⟨Prod.fst, fun _ => rfl⟩

/-- The right factor refines the join: `combine k₁ k₂` reveals at least as much as `k₂`. -/
theorem refines_combine_right (k₁ k₂ : Observation X) : k₂.Refines (combine k₁ k₂) :=
  ⟨Prod.snd, fun _ => rfl⟩

/-- `combine` is the least upper bound for `Refines`: any kernel `k` that is
refined by both `k₁` and `k₂` is refined by `combine k₁ k₂`. -/
theorem combine_refines_of {k k₁ k₂ : Observation X} (h₁ : k₁.Refines k)
    (h₂ : k₂.Refines k) : (combine k₁ k₂).Refines k := by
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  exact ⟨fun y => (f₁ y, f₂ y), fun x => Prod.ext (hf₁ x) (hf₂ x)⟩

/--
`k.postcomp f` post-composes the projection of `k` with `f : k.1 → Y`,
yielding a kernel that automatically refines `k`.

This is the main tool for "downgrading" an observation: if a corruption mode
strips a field from the observation type, the new kernel is `postcomp` of the
old one with the field-removal map.
-/
def postcomp (k : Observation X) {Y : Type u} (f : k.1 → Y) : Observation X :=
  ⟨Y, fun x => f (k.2 x)⟩

theorem postcomp_refines (k : Observation X) {Y : Type u} (f : k.1 → Y) :
    (k.postcomp f).Refines k :=
  ⟨f, fun _ => rfl⟩

/--
`Observation.Action k m Cont` is the maximally general local node shape
associated to a kernel `k = ⟨Obs, toObs⟩`.

It asks the participant to commit to an entire family of continuations
indexed by the observation `o : Obs`: for each observed value `o`, an
effectful map sending each move `x : X` whose observation is `o` to its
continuation `Cont x`.

Operationally specialized shapes (the simpler `Σ-of-X`, `function-from-X`,
and `function-into-Cont` patterns) live in `Multiparty/Core.lean` as
`ViewMode.Action`; this is the universal shape that they all collapse to.
-/
def Action (k : Observation X) (m : Type u → Type u) (Cont : X → Type u) : Type u :=
  (o : k.1) → m ((x : X) → k.2 x = o → Cont x)

/-! ### Mathlib lattice typeclass instances

The instances below expose the information-lattice algebra of `Observation X`
through Mathlib's standard order classes. They are non-defining: each one is
a thin wrapper over the named operations above (`Observation.top`,
`Observation.bot`, `Refines`, `combine`).

A `SemilatticeSup` instance would require antisymmetry of `Refines`, which
fails in general (mutually refining kernels related by codomain bijections).
The file therefore exposes only `Max` for the `⊔` notation, and the join-style
lemmas are named theorems above.
-/

instance : Top (Observation X) := ⟨Observation.top X⟩

instance : Bot (Observation X) := ⟨Observation.bot X⟩

instance : LE (Observation X) := ⟨Refines⟩

instance : Preorder (Observation X) where
  le_refl := Refines.refl
  le_trans _ _ _ := Refines.trans

instance : OrderTop (Observation X) where
  le_top := refines_top

instance : OrderBot (Observation X) where
  bot_le := bot_refines

instance : Max (Observation X) := ⟨combine⟩

@[simp] theorem top_def : (⊤ : Observation X) = Observation.top X := rfl

@[simp] theorem bot_def : (⊥ : Observation X) = Observation.bot X := rfl

@[simp] theorem le_def {k₁ k₂ : Observation X} : k₁ ≤ k₂ ↔ k₁.Refines k₂ := Iff.rfl

@[simp] theorem sup_def (k₁ k₂ : Observation X) : k₁ ⊔ k₂ = combine k₁ k₂ := rfl

end Observation

end Multiparty
end Interaction
