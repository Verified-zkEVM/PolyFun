/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.PatternRunsOnMatter.Module
public import PolyFun.PFunctor.PatternRunsOnMatter.Dynamical
import Mathlib.Tactic.FinCases

/-!
# Regression tests for pattern running on matter

`FreeP.runOn` is natural in both generators with all eight source and target generator universes
independent. `FreeP.xi` is natural when the pattern's directions live in the universe
`max qA qB` that the matter polynomial `Q : PFunctor.{qA, qB}` induces.

The library relates `FreeP.runOn` only to other definitions. Its equation lemmas restate its body,
and `FreeP.runOn_eq_xi` identifies it with the universal construction `FreeP.xi`. A change that
alters the run together with its equation lemmas, or alters both constructions alike, still builds.
The concrete tests therefore check one run against values worked out by hand from the operational
rule: a pattern leaf stops, a pattern node pairs its label with the label of the matter root, and a
joint direction selects both the next pattern branch and the next matter subtree. They check the
whole output tree, the backward map at every output path, and the states that a dynamical system
reaches. Concrete matter mapped by `CofreeP.map` computes its labels by `rfl`.
-/

@[expose] public section

universe pA pB pA' pB' qA qB qA' qB'

namespace PFunctor
namespace PatternRunsOnMatterTest

/-- Naturality preserves all eight source/target generator universes. -/
example {P : PFunctor.{pA, pB}} {P' : PFunctor.{pA', pB'}}
    {Q : PFunctor.{qA, qB}} {Q' : PFunctor.{qA', qB'}}
    (f : Lens P P') (g : Lens Q Q') :
    FreeP.runOn P' Q' ∘ₗ (FreeP.map f ⊗ₗ CofreeP.map g) =
      FreeP.map (f ⊗ₗ g) ∘ₗ FreeP.runOn P Q :=
  FreeP.runOn_natural f g

example {P : PFunctor.{pA, max qA qB}}
    {P' : PFunctor.{pA', max qA' qB'}}
    {Q : PFunctor.{qA, qB}} {Q' : PFunctor.{qA', qB'}}
    (f : Lens P P') (g : Lens Q Q') :
    FreeP.xi P' Q' ∘ₗ (FreeP.map f ⊗ₗ CofreeP.map g) =
      FreeP.map (f ⊗ₗ g) ∘ₗ FreeP.xi P Q :=
  FreeP.xi_natural f g

/-! ## A concrete run

The pattern asks `false` at its root. After the answer `true` it asks `true` once more, and after
the answer `false` it stops. The matter branches three ways at every vertex, and the label of a
vertex records the last direction into it. Each output direction pairs a Boolean pattern direction
with a matter direction in `Fin 3`. -/

abbrev patternP : PFunctor := ⟨Bool, fun _ => Bool⟩

inductive MatterLabel where
  | initial
  | afterZero
  | afterOne
  | afterTwo
  deriving DecidableEq

abbrev matterP : PFunctor := ⟨MatterLabel, fun _ => Fin 3⟩

def matterStep (history : List (Fin 3)) : matterP (List (Fin 3)) :=
  ⟨match history.head? with
    | none => .initial
    | some 0 => .afterZero
    | some 1 => .afterOne
    | some _ => .afterTwo,
    fun direction => direction :: history⟩

def matter : (CofreeP matterP).A := M.corec matterStep []

def pattern : (FreeP patternP).A :=
  .liftBind false fun
    | true => .liftBind true fun _ => .pure PUnit.unit
    | false => .pure PUnit.unit

/-- The label of the matter vertex one edge below the root. -/
def labelAfter : Fin 3 → MatterLabel
  | 0 => .afterZero
  | 1 => .afterOne
  | _ => .afterTwo

/-- The run of `pattern` on `matter`, written out by hand. Its root pairs the two root labels.
Below the pattern answer `true`, the second node pairs the pattern label `true` with the label of
the matter child that the output direction selects. Below the answer `false` the run stops,
because the pattern does. -/
def expectedRun : FreeM (patternP ⊗ matterP) PUnit :=
  .liftBind (false, .initial) fun
    | (true, q) => .liftBind (true, labelAfter q) fun _ => .pure PUnit.unit
    | (false, _) => .pure PUnit.unit

/-! The forward map produces exactly `expectedRun`. The test fails if the run does not move the
matter to the selected child, or gives a node the wrong pattern or matter label. It also fails if
the run stops before the pattern does, or continues after a pattern leaf. -/

example : (FreeP.runOn patternP matterP).toFunA (pattern, matter) = expectedRun := by
  change FreeM.liftBind _ _ = FreeM.liftBind _ _
  congr 1
  funext ⟨p, q⟩
  change Fin 3 at q
  cases p <;> fin_cases q <;> rfl

/-! The backward map sends each output path to the complete pattern path and to the matter vertex
that the path's matter directions reach, in order. The directions stay symbolic, so each example
covers every output path below one pattern answer. The test fails if the backward map returns a
shorter vertex, such as the root or the vertex after the first edge only, or takes the edges in
another order. The forward test cannot detect a vertex that keeps only the first edge, because the
forward tree stays the same. -/

/-- Below the answer `false` the pattern stops after one step, and the matter stops with it. -/
example (q : Fin 3) :
    (FreeP.runOn patternP matterP).toFunB (pattern, matter) ⟨(false, q), ⟨⟩⟩ =
      (⟨false, ⟨⟩⟩, .child q (.root _)) :=
  rfl

example (q₁ : Fin 3) (p₂ : Bool) (q₂ : Fin 3) :
    (FreeP.runOn patternP matterP).toFunB (pattern, matter) ⟨(true, q₁), ⟨(p₂, q₂), ⟨⟩⟩⟩ =
      (⟨true, ⟨p₂, ⟨⟩⟩⟩, .child q₁ (.child q₂ (.root _))) :=
  rfl

/-! ## Mapped matter

`rfl` computes the labels of a concrete matter tree mapped by `CofreeP.map`, at the root and at a
child reached through a pulled-back direction. These examples fail if `M.mapLens` stops computing,
for example because it is made irreducible. -/

/-- Rotate ternary directions while changing the visible matter state. -/
def matterRotate : Lens matterP matterP :=
  (fun label => match label with
    | .initial => .afterOne
    | .afterZero => .afterTwo
    | .afterOne => .initial
    | .afterTwo => .afterZero) ⇆
  (fun _ direction => (direction + 1) % 3)

example : M.head ((CofreeP.map matterRotate).toFunA matter) = .afterOne := rfl

example : M.head (M.children ((CofreeP.map matterRotate).toFunA matter) 2) = .afterTwo := rfl

attribute [local irreducible] M.mapLens in
/-- Control: once `M.mapLens` is irreducible, `rfl` no longer computes the mapped label. -/
example : True := by
  fail_if_success
    have : M.head ((CofreeP.map matterRotate).toFunA matter) = .afterOne := rfl
  trivial

/-! ## Matter from a dynamical system

`historySystem` stores the directions it has received, most recent first, and exposes the label of
the last one, as `matterStep` does. -/

def historySystem : DynSystem (List (Fin 3)) matterP :=
  DynSystem.mk' (fun history => (matterStep history).1) fun history direction =>
    direction :: history

/-! The backward map of `FreeP.runOnSystem` labels each output path with the state that the system
reaches when it takes the path's matter directions in order. `CofreeP.unfoldDirection` computes
these states by well-founded recursion, so the proofs rewrite with its unfolding equations instead
of using `rfl`. The tests fail if the label is the initial state or the state after part of the
path, such as its first or last edge alone. They also fail if the system takes the edges in reverse
order. -/

theorem runOnSystem_historySystem_toFunB_false (state : List (Fin 3)) (q : Fin 3) :
    (FreeP.runOnSystem patternP historySystem).toFunB (pattern, state) ⟨(false, q), ⟨⟩⟩ =
      (⟨false, ⟨⟩⟩, [q] ++ state) := by
  change (_, CofreeP.unfoldDirection (stateComonoid _) historySystem state (.child q (.root _))) = _
  simp only [CofreeP.unfoldDirection_child, M.Vertex.castEquiv_root,
    CofreeP.unfoldDirection_root]
  rfl

example (state : List (Fin 3)) (q₁ : Fin 3) (p₂ : Bool) (q₂ : Fin 3) :
    (FreeP.runOnSystem patternP historySystem).toFunB (pattern, state)
        ⟨(true, q₁), ⟨(p₂, q₂), ⟨⟩⟩⟩ =
      (⟨true, ⟨p₂, ⟨⟩⟩⟩, [q₂, q₁] ++ state) := by
  change (_, CofreeP.unfoldDirection (stateComonoid _) historySystem state
    (.child q₁ (.child q₂ (.root _)))) = _
  simp only [CofreeP.unfoldDirection_child, M.Vertex.castEquiv_child, M.Vertex.castEquiv_root,
    CofreeP.unfoldDirection_root]
  rfl

/-! `FreeP.runOnSystem_toFunA_eq_of_obsEq` needs its hypothesis, and its conclusion covers output
shapes only. The histories `[]` and `[0]` expose different labels, so their runs differ at the
root. The histories `[0]` and `[0, 1]` end in the same direction, so they are observationally
equivalent. Their runs have the same shape, but the backward map labels one output path with two
different states. The first example fails if the output shape stops depending on the state. The
second fails if the labels stop recording the state actually reached, for example if they record
only what the state exposes. -/

/-- The labels at the root of an output tree, if it has a root node. -/
def rootLabels : FreeM (patternP ⊗ matterP) PUnit → Option (Bool × MatterLabel)
  | .pure _ => none
  | .liftBind labels _ => some labels

example : (FreeP.runOnSystem patternP historySystem).toFunA (pattern, []) ≠
    (FreeP.runOnSystem patternP historySystem).toFunA (pattern, [0]) := by
  intro h
  exact absurd (congrArg rootLabels h) (by decide)

/-- Histories with the same last direction are related by a simulation. -/
theorem historySystem_isSimulation :
    DynSystem.IsSimulation historySystem historySystem fun h₁ h₂ => h₁.head? = h₂.head? where
  expose_eq {h₁ h₂} h := by
    change (matterStep h₁).1 = (matterStep h₂).1
    simp only [matterStep, h]
  update_rel _ _ := by
    simp only [eq_rec_constant]
    rfl

example : DynSystem.ObsEq historySystem historySystem [0] [0, 1] ∧
    (FreeP.runOnSystem patternP historySystem).toFunB (pattern, [0]) ⟨(false, 0), ⟨⟩⟩ ≠
      (FreeP.runOnSystem patternP historySystem).toFunB (pattern, [0, 1]) ⟨(false, 0), ⟨⟩⟩ := by
  refine ⟨DynSystem.obsEq_of_isSimulation historySystem_isSimulation rfl, fun h => ?_⟩
  rw [runOnSystem_historySystem_toFunB_false, runOnSystem_historySystem_toFunB_false] at h
  exact absurd (congrArg Prod.snd h) (by decide)

end PatternRunsOnMatterTest
end PFunctor
