/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Cofree.Universal
public import PolyFun.PFunctor.Dynamical.Trajectory

/-!
# Dynamical systems as cofree-comonoid mates

A dynamical system `s : DynSystem S P` is a lens from the state polynomial `selfMonomial S` to its
interface `P`. The object map of coiteration from `stateComonoid S` is the behavior map
`s.behavior` of `PolyFun/PFunctor/Dynamical/Trajectory.lean`. In the homogeneous universe
setting described below, the cofree universal property gives a unique retrofunctor
`s.cofreeMate` from `stateComonoid S` to `CofreeP.comonoid P` whose one-step restriction is `s`.
Its backward map sends each finite behavior vertex to the state reached there.

## Main definitions

* `PFunctor.DynSystem.labeledTrajectory`: the trajectory of a system with every reached state
  labeled by a given function.
* `PFunctor.DynSystem.mateObj`: the coiterated mate lens applied to an initial state and a
  labeling of states.
* `PFunctor.DynSystem.cofreeMate`: the retrofunctor from the state comonoid to the cofree
  comonoid on `P` that corresponds to the system.

## Main statements

* `PFunctor.DynSystem.unfoldShape_stateComonoid`: the object map of coiteration from the state
  comonoid is `DynSystem.behavior`.
* `PFunctor.DynSystem.decode_mateObj`: decoding `mateObj` gives `labeledTrajectory`.
* `PFunctor.DynSystem.restrict_cofreeMate`: the mate restricts to the system on the one-step
  cogenerator.
* `PFunctor.DynSystem.cofreeMate_unique`: any retrofunctor with that one-step restriction equals
  the mate.
* `PFunctor.DynSystem.trajectory_eq_selfLabel_cofreeMate`: the trajectory is the mate's
  behavior tree with each node labeled by its exposed position.

## Implementation notes

The object-map comparison keeps the state and interface universes independent. To package
the mate as a homogeneous `Comonoid.Hom` for `P : PFunctor.{uA, uB}`, take
`S : Type (max uA uB)`.
-/

@[expose] public section

universe uS uA uB uα

namespace PFunctor
namespace DynSystem

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the mate equations below rewrite through these constants there.
`implicit_reducible` (unlike `reducible`) leaves simp validation and instance
resolution untouched, and needs no `allowUnsafeReducibility`. -/
attribute [local implicit_reducible] Comonoid.identity Comonoid.target Comonoid.compose Lens.mapObj

variable {S : Type uS} {P : PFunctor.{uA, uB}} {α : Type uα}

/-! ## Generic coiteration and behavior -/

/-- Cofree-comonoid coiteration from the state comonoid has exactly the
terminal-coalgebra behavior `DynSystem.behavior` as its object map.  The state and
interface universes remain independent because this theorem does not package a
`Comonoid.Hom`. Its definitional proof relies on the state comonoid target
reducing to the selected direction (up to proof-irrelevant dependent casts),
exactly as `Lens.fixState` does. -/
theorem unfoldShape_stateComonoid (system : DynSystem S P) :
    CofreeP.unfoldShape (stateComonoid S) system = system.behavior := rfl

/-! ## Vertex-labeled mate semantics -/

/-- The trajectory of a dynamical system with every reached state
labeled by `label`. -/
def labeledTrajectory (system : DynSystem S P) (label : S → α) (state : S) : CofreeC P α :=
  M.corec
    (fun current =>
      .mk (label current, system.expose current)
        (fun direction => system.update current direction))
    state

/-- One-step unfolding of a labeled trajectory. -/
theorem dest_labeledTrajectory (system : DynSystem S P) (label : S → α) (state : S) :
    M.dest (labeledTrajectory system label state) =
      .mk (label state, system.expose state) (fun direction =>
        labeledTrajectory system label (system.update state direction)) := by
  unfold labeledTrajectory
  rw [M.dest_corec]
  rfl

@[simp]
theorem head_labeledTrajectory (system : DynSystem S P) (label : S → α) (state : S) :
    CofreeC.head (labeledTrajectory system label state) = label state := by
  simp only [CofreeC.head, dest_labeledTrajectory, Obj.fst_mk]

@[simp]
theorem tail_labeledTrajectory (system : DynSystem S P) (label : S → α) (state : S) :
    CofreeC.tail (labeledTrajectory system label state) =
      .mk (system.expose state) (fun direction =>
        labeledTrajectory system label (system.update state direction)) := by
  simp only [CofreeC.tail]
  rw [dest_labeledTrajectory]
  rfl

/-- Apply the generic coiterated mate lens to an initial state carrying an
arbitrary state labeling. Its shape records behavior and its label at a
finite vertex records `label` applied to the state reached there. -/
def mateObj (system : DynSystem S P) (state : S) (label : S → α) : (CofreeP P).Obj α :=
  Lens.mapObj (CofreeP.unfoldLens (stateComonoid S) system)
    (Obj.mk state label : (selfMonomial S).Obj α)

-- `mateObj_child` rewrites through `mateObj` in the type of a bound direction.
attribute [local implicit_reducible] mateObj

/-- The unlabeled shape underlying `mateObj` is the behavior tree. -/
@[simp]
theorem mateObj_shape (system : DynSystem S P) (state : S) (label : S → α) :
    (mateObj system state label).1 = system.behavior state :=
  congrFun (unfoldShape_stateComonoid system) state

private theorem unfoldDirection_stateComonoid_child (system : DynSystem S P) (state : S)
    (direction : P.B (M.head
      (CofreeP.unfoldShape (stateComonoid S) system state)))
    (next : M.Vertex
      (M.children
        (CofreeP.unfoldShape (stateComonoid S) system state) direction)) :
    CofreeP.unfoldDirection (stateComonoid S) system state
        (.child direction next) =
      CofreeP.unfoldDirection (stateComonoid S) system
        (CofreeP.unfoldRootDirection
          (stateComonoid S) system state direction)
        (cast (congrArg M.Vertex
          (CofreeP.children_unfoldShape
            (stateComonoid S) system state direction)) next) := by
  rw [CofreeP.unfoldDirection.eq_def]
  rfl

/-- Taking one child of the object-level dynamical mate advances the system
state by exactly the selected direction, while preserving the state labeling.
The cast only transports across the definitional presentation of the unfolded
behavior tree. -/
theorem mateObj_child (system : DynSystem S P) (state : S) (label : S → α)
    (direction : P.B (M.head (mateObj system state label).1)) :
    CofreeP.childObj (mateObj system state label) direction =
      mateObj system (system.update state
        (cast (congrArg P.B
          (CofreeP.head_unfoldShape (stateComonoid S) system state))
          direction)) label := by
  have childEq := CofreeP.children_unfoldShape
    (stateComonoid S) system state direction
  apply Sigma.ext childEq
  apply Function.hfunext (congrArg M.Vertex childEq)
  intro leftVertex rightVertex hVertex
  have hcast : cast (congrArg M.Vertex childEq) leftVertex = rightVertex :=
    (cast_eq_iff_heq).2 hVertex
  subst rightVertex
  apply heq_of_eq
  change label
      (CofreeP.unfoldDirection (stateComonoid S) system state
        (.child direction leftVertex)) =
    label
      (CofreeP.unfoldDirection (stateComonoid S) system
        (CofreeP.unfoldRootDirection
          (stateComonoid S) system state direction)
        (cast (congrArg M.Vertex childEq) leftVertex))
  rw [unfoldDirection_stateComonoid_child]

private theorem decodeStep_mateObj (system : DynSystem S P) (state : S) (label : S → α) :
    CofreeP.decodeStep (mateObj system state label) =
      ⟨(label state, system.expose state), fun direction =>
        mateObj system (system.update state direction) label⟩ := by
  have hPosition :
      (CofreeP.decodeStep (mateObj system state label)).1 =
        (label state, system.expose state) := by
    apply Prod.ext
    · change label
          (CofreeP.unfoldDirection (stateComonoid S) system state
            (.root (CofreeP.unfoldShape
              (stateComonoid S) system state))) = label state
      rw [CofreeP.unfoldDirection_root]
      rfl
    · exact CofreeP.head_unfoldShape
        (stateComonoid S) system state
  apply Sigma.ext hPosition
  apply Function.hfunext
    (congrArg (constProd P α).B hPosition)
  intro leftDirection rightDirection hDirection
  apply heq_of_eq
  have hSource :
      cast (congrArg P.B
        (CofreeP.head_unfoldShape
          (stateComonoid S) system state)) leftDirection =
        rightDirection := by
    apply eq_of_heq
    exact (cast_heq _ leftDirection).trans hDirection
  calc
    (CofreeP.decodeStep (mateObj system state label)).2 leftDirection =
        mateObj system (system.update state
          (cast (congrArg P.B
            (CofreeP.head_unfoldShape
              (stateComonoid S) system state)) leftDirection)) label :=
      mateObj_child system state label leftDirection
    _ = mateObj system (system.update state rightDirection) label := by
      cases hSource
      rfl

/-- Decoding the vertex-labeled object produced by the generic mate lens gives
the trajectory labeled by `label` applied to the states reached at its finite
vertices. -/
@[simp]
theorem decode_mateObj (system : DynSystem S P) (state : S) (label : S → α) :
    CofreeP.decode (mateObj system state label) =
      labeledTrajectory system label state := by
  change M.corec CofreeP.decodeStep (mateObj system state label) =
    M.corec
      (fun current =>
        ⟨(label current, system.expose current),
          fun direction => system.update current direction⟩)
      state
  refine M.corec_eq_corec _ _
    (fun object current => object = mateObj system current label)
    _ _ rfl ?_
  rintro _ current rfl
  refine ⟨(label current, system.expose current),
    (fun direction => mateObj system (system.update current direction) label),
    system.update current, decodeStep_mateObj system current label, rfl, ?_⟩
  intro direction
  rfl

/-- Labeling states by their exposed positions recovers
`DynSystem.trajectory`. -/
@[simp]
theorem labeledTrajectory_expose (system : DynSystem S P) (state : S) :
    labeledTrajectory system system.expose state = system.trajectory state :=
  rfl

/-- Applying the mate lens to the exposed-position labeling and decoding it
recovers the cofree trajectory `DynSystem.trajectory`. -/
theorem decode_mateObj_expose (system : DynSystem S P) (state : S) :
    CofreeP.decode (mateObj system state system.expose) =
      system.trajectory state := by
  rw [decode_mateObj, labeledTrajectory_expose]

/-! ## The universe-local retrofunctor mate -/

section Mate

variable {S : Type (max uA uB)}

/-- The retrofunctor mate of a dynamical system under the universe-local
cofree-comonoid hom-set equivalence. -/
def cofreeMate (system : DynSystem S P) :
    Comonoid.Hom (stateComonoid S) (CofreeP.comonoid P) :=
  CofreeP.extend (stateComonoid S) system

theorem cofreeMate_toLens (system : DynSystem S P) :
    system.cofreeMate.toLens = CofreeP.unfoldLens (stateComonoid S) system := rfl

/-- The mate's object map is the terminal-coalgebra behavior `DynSystem.behavior`. -/
theorem cofreeMate_toFunA (system : DynSystem S P) :
    system.cofreeMate.toLens.toFunA = system.behavior :=
  unfoldShape_stateComonoid system

/-- The mate's dependent backward map pulls a finite behavior vertex back to
the state reached at that vertex. -/
theorem cofreeMate_toFunB (system : DynSystem S P) (state : S)
    (vertex : M.Vertex (system.cofreeMate.toLens.toFunA state)) :
    system.cofreeMate.toLens.toFunB state vertex =
      CofreeP.unfoldDirection (stateComonoid S) system state vertex :=
  rfl

/-- Restricting a dynamical system's cofree mate to the one-step cogenerator
recovers the original system. -/
@[simp]
theorem restrict_cofreeMate (system : DynSystem S P) :
    CofreeP.restrict (stateComonoid S) system.cofreeMate = system :=
  CofreeP.restrict_extend _ _

/-- A dynamical system's cofree mate is the unique full retrofunctor with the
given one-step restriction.  This includes uniqueness of the dependent
backward map, not only of the behavior-tree object map. -/
theorem cofreeMate_unique (system : DynSystem S P)
    (hom : Comonoid.Hom (stateComonoid S) (CofreeP.comonoid P))
    (h : CofreeP.restrict (stateComonoid S) hom = system) :
    hom = system.cofreeMate := by
  calc
    hom = CofreeP.extend (stateComonoid S)
        (CofreeP.restrict (stateComonoid S) hom) :=
      (CofreeP.extend_restrict _ hom).symm
    _ = CofreeP.extend (stateComonoid S) system := congrArg _ h
    _ = system.cofreeMate := rfl

/-- The cofree trajectory `DynSystem.trajectory` is the mate's behavior shape labeled by
the position exposed at every state. -/
theorem trajectory_eq_selfLabel_cofreeMate (system : DynSystem S P) (state : S) :
    system.trajectory state =
      M.selfLabel (system.cofreeMate.toLens.toFunA state) := by
  rw [cofreeMate_toFunA]
  exact system.trajectory_eq_selfLabel_behavior state

end Mate

end DynSystem
end PFunctor
