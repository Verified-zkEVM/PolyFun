/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.OpenTheory.PlugFactorization
public import PolyFun.Interaction.Open.SubTheory

/-!
# Pointwise families of open theories

This module packages an indexed family `T : ι → OpenTheory` as one open
theory whose systems are indexed families of systems. All structural
operations act pointwise, so every tier of the `OpenTheory` lawfulness
hierarchy lifts componentwise.

The construction is structural and does not assign any computational
meaning to the index. A development built on it may instantiate `ι` with a
security parameter and put an asymptotic observation on the resulting
closed-system families without introducing probability or complexity into
PolyFun.

`SubTheory.pi` similarly packages a family of allowed-system predicates as
one sub-theory. Its membership condition is uniform at the family level:
callers may instead define a custom sub-theory when admissibility relates
different indices, as polynomial-time realizability normally does.

## Main definitions

* `Interaction.Open.OpenTheory.pi`: the pointwise open theory of a family of open theories,
  with every tier of the law hierarchy lifted componentwise.
* `Interaction.Open.SubTheory.pi`: the pointwise sub-theory of a family of sub-theories.
-/

public section

universe u v

namespace Interaction
namespace Open

namespace OpenTheory

/-- The pointwise open theory associated to a family `T : ι → OpenTheory`.

An object at boundary `Δ` selects an object of `T i` at the same boundary for
every index `i`. Boundary adaptation, parallel composition, wiring, and
plugging are all performed pointwise. -/
@[expose]
def pi {ι : Type v} (T : ι → Open.OpenTheory.{u}) : Open.OpenTheory.{max u v} where
  Obj Δ := ∀ i, (T i).Obj Δ
  map f W i := (T i).map f (W i)
  par W₁ W₂ i := (T i).par (W₁ i) (W₂ i)
  wire W₁ W₂ i := (T i).wire (W₁ i) (W₂ i)
  plug W K i := (T i).plug (W i) (K i)

/-- The unit of `pi T` is the family of units. -/
instance {ι : Type v} {T : ι → Open.OpenTheory.{u}}
    [∀ i, HasUnit (T i)] : HasUnit (pi T) where
  unit i := HasUnit.unit (T := T i)

/-- The identity wire of `pi T` is the family of identity wires. -/
instance {ι : Type v} {T : ι → Open.OpenTheory.{u}}
    [∀ i, HasIdWire (T i)] : HasIdWire (pi T) where
  idWire Γ i := HasIdWire.idWire (T := T i) Γ

/-- `IsLawfulMap` lifts pointwise from the components to `pi T`. -/
instance {ι : Type v} {T : ι → Open.OpenTheory.{u}}
    [∀ i, IsLawfulMap (T i)] : IsLawfulMap (pi T) where
  map_id W := funext fun i => OpenTheory.map_id (T := T i) (W i)
  map_comp g f W := funext fun i => OpenTheory.map_comp (T := T i) g f (W i)

/-- `IsLawfulPar` lifts pointwise from the components to `pi T`. -/
instance {ι : Type v} {T : ι → Open.OpenTheory.{u}}
    [∀ i, IsLawfulPar (T i)] : IsLawfulPar (pi T) where
  map_id W := funext fun i => OpenTheory.map_id (T := T i) (W i)
  map_comp g f W := funext fun i => OpenTheory.map_comp (T := T i) g f (W i)
  map_par f₁ f₂ W₁ W₂ :=
    funext fun i => OpenTheory.map_par (T := T i) f₁ f₂ (W₁ i) (W₂ i)

/-- `IsLawfulWire` lifts pointwise from the components to `pi T`. -/
instance {ι : Type v} {T : ι → Open.OpenTheory.{u}}
    [∀ i, IsLawfulWire (T i)] : IsLawfulWire (pi T) where
  map_id W := funext fun i => OpenTheory.map_id (T := T i) (W i)
  map_comp g f W := funext fun i => OpenTheory.map_comp (T := T i) g f (W i)
  map_wire f₁ f₂ W₁ W₂ :=
    funext fun i => OpenTheory.map_wire (T := T i) f₁ f₂ (W₁ i) (W₂ i)

/-- `IsLawfulPlug` lifts pointwise from the components to `pi T`. -/
instance {ι : Type v} {T : ι → Open.OpenTheory.{u}}
    [∀ i, IsLawfulPlug (T i)] : IsLawfulPlug (pi T) where
  map_id W := funext fun i => OpenTheory.map_id (T := T i) (W i)
  map_comp g f W := funext fun i => OpenTheory.map_comp (T := T i) g f (W i)
  map_plug f W K := funext fun i => OpenTheory.map_plug (T := T i) f (W i) (K i)

/-- `IsLawful` lifts pointwise from the components to `pi T`. -/
instance {ι : Type v} {T : ι → Open.OpenTheory.{u}}
    [∀ i, IsLawful (T i)] : IsLawful (pi T) where
  map_id W := funext fun i => OpenTheory.map_id (T := T i) (W i)
  map_comp g f W := funext fun i => OpenTheory.map_comp (T := T i) g f (W i)
  map_par f₁ f₂ W₁ W₂ :=
    funext fun i => OpenTheory.map_par (T := T i) f₁ f₂ (W₁ i) (W₂ i)
  map_wire f₁ f₂ W₁ W₂ :=
    funext fun i => OpenTheory.map_wire (T := T i) f₁ f₂ (W₁ i) (W₂ i)
  map_plug f W K := funext fun i => OpenTheory.map_plug (T := T i) f (W i) (K i)

/-- `IsMonoidal` lifts pointwise from the components to `pi T`. -/
instance {ι : Type v} {T : ι → Open.OpenTheory.{u}}
    [∀ i, IsMonoidal (T i)] : IsMonoidal (pi T) where
  toIsLawful := inferInstance
  toHasUnit := inferInstance
  par_assoc W₁ W₂ W₃ :=
    funext fun i => OpenTheory.par_assoc (T := T i) (W₁ i) (W₂ i) (W₃ i)
  par_comm W₁ W₂ :=
    funext fun i => OpenTheory.par_comm (T := T i) (W₁ i) (W₂ i)
  par_leftUnit W :=
    funext fun i => OpenTheory.par_leftUnit (T := T i) (W i)
  par_rightUnit W :=
    funext fun i => OpenTheory.par_rightUnit (T := T i) (W i)

/-- `IsTraced` lifts pointwise from the components to `pi T`. -/
instance {ι : Type v} {T : ι → Open.OpenTheory.{u}}
    [∀ i, IsTraced (T i)] : IsTraced (pi T) where
  toIsMonoidal := inferInstance
  wire_assoc W₁ W₂ W₃ :=
    funext fun i => OpenTheory.wire_assoc (T := T i) (W₁ i) (W₂ i) (W₃ i)
  wire_par_superpose W₁ W₂ W₃ :=
    funext fun i => OpenTheory.wire_par_superpose (T := T i) (W₁ i) (W₂ i) (W₃ i)
  wire_comm W₁ W₂ :=
    funext fun i => OpenTheory.wire_comm (T := T i) (W₁ i) (W₂ i)

/-- `IsCompactClosed` lifts pointwise from the components to `pi T`. -/
instance {ι : Type v} {T : ι → Open.OpenTheory.{u}}
    [∀ i, IsCompactClosed (T i)] : IsCompactClosed (pi T) where
  toIsTraced := inferInstance
  toHasIdWire := inferInstance
  wire_idWire _Γ _ W₂ :=
    funext fun i => OpenTheory.wire_idWire (T := T i) (W₂ i)
  wire_idWire_right _Γ _ W₁ :=
    funext fun i => OpenTheory.wire_idWire_right (T := T i) (W₁ i)
  unit_eq := funext fun i => OpenTheory.unit_eq (T := T i)

/-- `HasPlugFactorization` lifts pointwise from the components to `pi T`. -/
instance {ι : Type v} {T : ι → Open.OpenTheory.{u}}
    [∀ i, HasPlugFactorization (T i)] : HasPlugFactorization (pi T) where
  toIsLawful := inferInstance
  plug_comm W K := funext fun i => OpenTheory.plug_comm (T := T i) (W i) (K i)
  close_par_left W₁ W₂ K :=
    funext fun i => OpenTheory.close_par_left (T := T i) (W₁ i) (W₂ i) (K i)
  close_par_right W₁ W₂ K :=
    funext fun i => OpenTheory.close_par_right (T := T i) (W₁ i) (W₂ i) (K i)
  close_wire_left W₁ W₂ K :=
    funext fun i => OpenTheory.close_wire_left (T := T i) (W₁ i) (W₂ i) (K i)
  close_wire_right W₁ W₂ K :=
    funext fun i => OpenTheory.close_wire_right (T := T i) (W₁ i) (W₂ i) (K i)

/-- `HasPlugWireFactor` lifts pointwise from the components to `pi T`. -/
instance {ι : Type v} {T : ι → Open.OpenTheory.{u}}
    [∀ i, HasPlugWireFactor (T i)] : HasPlugWireFactor (pi T) where
  toIsCompactClosed := inferInstance
  plug_eq_wire W K :=
    funext fun i => OpenTheory.plug_eq_wire (T := T i) (W i) (K i)
  plug_par_left W₁ W₂ K :=
    funext fun i => OpenTheory.plug_par_left (T := T i) (W₁ i) (W₂ i) (K i)
  plug_wire_left W₁ W₂ K :=
    funext fun i => OpenTheory.plug_wire_left (T := T i) (W₁ i) (W₂ i) (K i)

end OpenTheory

namespace SubTheory

/-- The pointwise sub-theory of an indexed family of sub-theories. -/
@[expose]
def pi {ι : Type v} {T : ι → OpenTheory.{u}} (D : ∀ i, SubTheory (T i)) :
    SubTheory (OpenTheory.pi T) where
  mem W := ∀ i, (D i).mem (W i)
  mem_map f hW i := (D i).mem_map f (hW i)
  mem_par hW₁ hW₂ i := (D i).mem_par (hW₁ i) (hW₂ i)
  mem_wire hW₁ hW₂ i := (D i).mem_wire (hW₁ i) (hW₂ i)

/-- The pointwise sub-theory is plug-closed when every component is. -/
instance {ι : Type v} {T : ι → OpenTheory.{u}}
    {D : ∀ i, SubTheory (T i)} [∀ i, (D i).IsPlugClosed] :
    (pi D).IsPlugClosed where
  mem_plug hW hK i := SubTheory.IsPlugClosed.mem_plug (D := D i) (hW i) (hK i)

/-- The pointwise sub-theory is structural when every component is. -/
instance {ι : Type v} {T : ι → OpenTheory.{u}}
    {D : ∀ i, SubTheory (T i)} [∀ i, OpenTheory.HasUnit (T i)]
    [∀ i, OpenTheory.HasIdWire (T i)] [∀ i, (D i).IsStructural] :
    (pi D).IsStructural where
  mem_unit i := SubTheory.IsStructural.mem_unit (D := D i)
  mem_idWire Γ i := SubTheory.IsStructural.mem_idWire (D := D i) Γ

end SubTheory

end Open
end Interaction
