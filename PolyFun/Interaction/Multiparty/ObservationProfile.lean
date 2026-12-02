/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Multiparty.Profile

/-!
# Observation profiles for compositional reasoning about disclosure

An observation profile gives every party its own observation kernel of a node. It is the kernel
form of the view profiles of `PolyFun/Interaction/Multiparty/Profile.lean`: a node context whose
value at move space `X` is `Party → Observation X`. Profiles inherit the information lattice of
`Multiparty.Observation` pointwise, which supports compositional reasoning about what each party
observes.

The two forms serve different purposes:

* `ViewMode X`, with four modes, is the operationally convenient form: its `Action` types reduce
  by `rfl` for each pattern, and it is the input to `Profile.Strategy`.
* `Observation X = Σ Obs : Type u, X → Obs` is the universal form, and carries an algebra of
  observations: refinement is a factorization, combining the views of a coalition is a product,
  and observation policies indexed by corruption modes produce maps
  `mode → party → Observation`.

`ObservationProfile.toViewProfile` turns an observation profile into a `ViewProfile` through the
universal `.react` constructor (`Observation.toViewMode`). With it, `Profile.Strategy` accepts
observation profiles unchanged. The conversion drops the operational `.pick`, `.observe` and
`.hidden` shapes. For protocols where some parties need those shapes, build `ViewProfile`s
directly and use `ObservationProfile` only where the kernel algebra is needed.

## Main definitions

* `Interaction.Multiparty.Profile.ObservationProfile`: the node context that assigns every party
  an observation kernel.
* `Interaction.Multiparty.Profile.ObservationProfile.toViewProfile`: the view profile with the
  `react` view of each party's kernel.

## Implementation notes

`Observation X` has Mathlib's `Top`, `Bot`, `LE`, `Preorder`, `OrderTop`, `OrderBot` and `Max`
instances (see `PolyFun/Interaction/Multiparty/Observation.lean`). The profile type
`Party → Observation X` inherits them pointwise through `Pi.preorder`, `Pi.instOrderTop`,
`Pi.instOrderBot` and the pointwise `Max` instance:

* `(⊤ : ObservationProfile Party X)` is the profile in which every party has `Observation.top`
  and sees the whole move;
* `(⊥ : ObservationProfile Party X)` is the profile in which every party has `Observation.bot`
  and sees nothing;
* `k₁ ≤ k₂` means that `k₁` is no more revealing than `k₂` at every party
  (`∀ p, (k₁ p).Refines (k₂ p)`, by `Pi.le_def`);
* `k₁ ⊔ k₂` is the pointwise product, the join: each party gets the joint observation of `k₁ p`
  and `k₂ p`;
* `bot_le` and `le_top` follow from the pointwise `OrderBot` and `OrderTop` instances.

Per-party refinement can also be stated directly as `(k₁ p).Refines (k₂ p)`.

The dual meet is not provided, for the same reason as in
`PolyFun/Interaction/Multiparty/Observation.lean`: it requires quotienting `X` by the joint
indistinguishability relation, and `Refines` is only a preorder, not antisymmetric.
-/

public section

universe u v

namespace Interaction
namespace Multiparty
namespace Profile

/--
`ObservationProfile Party X` assigns to each party its observation kernel of
a node whose move space is `X`.

This is the kernel-form analogue of `ViewProfile`. The two are related by
`ObservationProfile.toViewProfile`, which lifts each per-party observation
into a `ViewMode` via the universal `.react` constructor
(`Observation.toViewMode`).

For most strategy-side use, work with `ViewProfile`. For compositional
reasoning about observation algebra (refinement, coalition combination,
corruption-indexed observation policies), build `ObservationProfile`s and
convert at the boundary.

The pointwise information-lattice algebra (`⊤`, `⊥`, `≤`, `⊔`, plus the
standard `bot_le` and `le_top` lemmas) is inherited from the per-party
`Observation X` instances via `Pi.preorder`, `Pi.instOrderTop`,
`Pi.instOrderBot`, and the pointwise `Max` instance.
-/
abbrev ObservationProfile (Party : Type u) : TypeTree.Node.Context.{u, u + 1} :=
  fun X => Party → Observation X

namespace ObservationProfile

variable {Party : Type u} {X : Type u}

/--
`ObservationProfile.toViewProfile k` lifts a per-party observation profile to
a per-party view profile via `Observation.toViewMode`.

Concretely each party's view becomes the universal `.react` form of its
observation. This is the bridge between the kernel-form algebra of
`ObservationProfile` and the endpoint-shape API of `ViewProfile` /
`Profile.Strategy`.

Caveat: this lifting forgets the operational `.pick` / `.observe` /
`.hidden` shapes. For protocols where a participant's endpoint should
genuinely have the `Σ-of-X` (pick) or function-from-X (observe) shape,
either build a mixed profile that uses `ViewMode` directly for those
parties, or compose the observation profile with a separate operational
decoration.
-/
@[expose]
def toViewProfile (k : ObservationProfile Party X) : ViewProfile Party X :=
  fun p => Observation.toViewMode (k p)

@[simp] theorem toViewProfile_apply (k : ObservationProfile Party X) (p : Party) :
    toViewProfile k p = Observation.toViewMode (k p) := rfl

end ObservationProfile

end Profile
end Multiparty
end Interaction
