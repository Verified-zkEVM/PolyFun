/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Dynamical.Responder.Parallel.DisplayedAssociativity

/-!
# Proof-relevant coherence of displayed parallel responder behavior

Displayed presentation homomorphisms lift the state-free parallel unit and symmetry laws of
`PolyFun/PFunctor/Dynamical/Responder/Parallel/Coherence.lean` to `Type`-valued displayed
responder evidence. Associativity is in
`PolyFun/PFunctor/Dynamical/Responder/Parallel/DisplayedAssociativity.lean`. Each law states
that reindexing a displayed parallel behavior along a structural displayed lens gives the
expected displayed behavior, after transport along the matching state-free law. The proofs pass
through private explicit responder presentations and transfer the result to the state-free
behaviors.

## Main definitions

* `PFunctor.Responder.zeroDisplayedCoalgebra`, `PFunctor.Responder.zeroDisplayedBehavior`: the
  displayed coalgebra and displayed behavior of the empty responder.

## Main statements

* `PFunctor.Responder.mapDisplayedBehavior_parallel_comm`: displayed parallel behavior is
  symmetric under `Display.Lens.parallelSumComm`.
* `PFunctor.Responder.mapDisplayedBehavior_parallel_zero_right`,
  `PFunctor.Responder.mapDisplayedBehavior_parallel_zero_left`: the empty displayed interface is
  a unit for displayed parallel behavior.
-/

@[expose] public section

universe uA₁ uA₂ uA₃ uB uC₁ uD₁ uC₂ uD₂ uC₃ uD₃ uLift

namespace PFunctor
namespace Responder

variable {P : PFunctor.{uA₁, uB}} {Q : PFunctor.{uA₂, uB}}


/-- The displayed braiding is a displayed presentation homomorphism between
the two raw parallel responder presentations. -/
private def parallelCommPresentationHom
    (S : Display.{uA₁, uB, uC₁, uD₁} P)
    (T : Display.{uA₂, uB, uC₂, uD₂} Q) :
    PresentationHom (Display.parallelSum S T)
      (Responder.parallel (Responder.terminal (P := P))
        (Responder.terminal (P := Q)))
      (fun state => Display.M (Display.responder S) state.1 ×
        Display.M (Display.responder T) state.2)
      (parallelCoalgebra (Responder.terminal (P := P))
        (Responder.terminal (P := Q))
        (Display.M (Display.responder S))
        (Display.M (Display.responder T))
        (Display.Coalgebra.terminal (Display.responder S))
        (Display.Coalgebra.terminal (Display.responder T)))
      (Responder.reindex
        (PFunctor.Handler.ofLens (PFunctor.Lens.parallelSumComm P Q))
        (Responder.parallel (Responder.terminal (P := Q))
          (Responder.terminal (P := P))))
      (fun state => Display.M (Display.responder T) state.1 ×
        Display.M (Display.responder S) state.2)
      (Responder.reindexCoalgebra (Display.parallelSum S T)
        (Display.parallelSum T S)
        (PFunctor.Handler.ofLens (PFunctor.Lens.parallelSumComm P Q))
        (Display.Lens.parallelSumComm S T).toHandler
        (Responder.parallel (Responder.terminal (P := Q))
          (Responder.terminal (P := P)))
        (parallelCoalgebra (Responder.terminal (P := Q))
          (Responder.terminal (P := P))
          (Display.M (Display.responder T))
          (Display.M (Display.responder S))
          (Display.Coalgebra.terminal (Display.responder T))
          (Display.Coalgebra.terminal (Display.responder S)))) where
  toState state := state.swap
  toWitness _ witness := witness.swap
  map_step := by
    rintro ⟨left, right⟩ ⟨displayedLeft, displayedRight⟩
    refine displayedTotalStepObj_ext _ _ _
      ((reindexBehavior_behavior _ _ _).symm.trans (mapBehavior_parallel_comm left right))
      ?_ (heq_of_eq (funext ?_))
    · refine Function.hfunext rfl fun operation _ hOperation => ?_
      cases hOperation
      cases operation <;> rfl
    · rintro ⟨⟨_ | _ | _, ⟨⟩⟩, contract⟩ <;> rfl

private theorem displayedBehavior_parallel_comm_presented
    (S : Display.{uA₁, uB, uC₁, uD₁} P)
    (T : Display.{uA₂, uB, uC₂, uD₂} Q)
    (left : PFunctor.M (P ⊸ y.{uA₁, uB}))
    (displayedLeft : Display.M (Display.responder S) left)
    (right : PFunctor.M (Q ⊸ y.{uA₂, uB}))
    (displayedRight : Display.M (Display.responder T) right) :
    Display.M.transport
        ((parallelCommPresentationHom S T).behavior_eq
          (left, right) (displayedLeft, displayedRight))
        (toDisplayedBehavior (Display.parallelSum S T)
          (Responder.reindex
            (PFunctor.Handler.ofLens (PFunctor.Lens.parallelSumComm P Q))
            (Responder.parallel (Responder.terminal (P := Q))
              (Responder.terminal (P := P))))
          (fun state => Display.M (Display.responder T) state.1 ×
            Display.M (Display.responder S) state.2)
          (Responder.reindexCoalgebra (Display.parallelSum S T)
            (Display.parallelSum T S)
            (PFunctor.Handler.ofLens (PFunctor.Lens.parallelSumComm P Q))
            (Display.Lens.parallelSumComm S T).toHandler
            (Responder.parallel (Responder.terminal (P := Q))
              (Responder.terminal (P := P)))
            (parallelCoalgebra (Responder.terminal (P := Q))
              (Responder.terminal (P := P))
              (Display.M (Display.responder T))
              (Display.M (Display.responder S))
              (Display.Coalgebra.terminal (Display.responder T))
              (Display.Coalgebra.terminal (Display.responder S))))
          (right, left) (displayedRight, displayedLeft)) =
      parallelDisplayedBehavior S T left displayedLeft right displayedRight :=
  (parallelCommPresentationHom S T).toDisplayedBehavior_naturality
    (left, right) (displayedLeft, displayedRight)

/-- The unique proof-relevant coalgebra over the empty responder. -/
def zeroDisplayedCoalgebra :
    Display.Coalgebra
      (Display.responder (Display.zero :
        Display (0 : PFunctor.{uA₁, uB})))
      (Responder.zero : Responder PUnit.{1}
        (0 : PFunctor.{uA₁, uB})).out
      (fun _ => PUnit.{1}) :=
  (Display.responderCoalgebraEquiv
    (Display.zero : Display (0 : PFunctor.{uA₁, uB}))
    (Responder.zero : Responder PUnit.{1}
      (0 : PFunctor.{uA₁, uB}))
    (fun _ => PUnit.{1})).symm
    fun _ _ query => query.elim

/-- Canonical displayed behavior of the empty interface. -/
def zeroDisplayedBehavior :
    Display.M
      (Display.responder (Display.zero :
        Display (0 : PFunctor.{uA₁, uB})))
      ((Responder.zero : Responder PUnit.{1}
        (0 : PFunctor.{uA₁, uB})).behavior PUnit.unit) :=
  toDisplayedBehavior
    (Display.zero : Display (0 : PFunctor.{uA₁, uB}))
    (Responder.zero : Responder PUnit.{1}
      (0 : PFunctor.{uA₁, uB}))
    (fun _ => PUnit.{1}) zeroDisplayedCoalgebra PUnit.unit PUnit.unit

/-- The displayed right unitor is a displayed presentation homomorphism
between raw responder presentations. -/
private def parallelZeroRightUnitorPresentationHom
    (S : Display.{uA₁, uB, uC₁, uD₁} P) :
    PresentationHom
      (Display.parallelSum S
        (Display.zero : Display (0 : PFunctor.{uA₂, uB})))
      (Responder.parallel (Responder.terminal (P := P))
        (Responder.zero : Responder PUnit.{1}
          (0 : PFunctor.{uA₂, uB})))
      (fun state => Display.M (Display.responder S) state.1 × PUnit)
      (parallelCoalgebra (Responder.terminal (P := P))
        (Responder.zero : Responder PUnit.{1}
          (0 : PFunctor.{uA₂, uB}))
        (Display.M (Display.responder S)) (fun _ => PUnit)
        (Display.Coalgebra.terminal (Display.responder S))
        zeroDisplayedCoalgebra)
      (Responder.reindex
        (PFunctor.Handler.ofLens
          (PFunctor.Lens.parallelSumZero P :
            PFunctor.Lens (P ∥ (0 : PFunctor.{uA₂, uB})) P))
        (Responder.terminal (P := P)))
      (Display.M (Display.responder S))
      (Responder.reindexCoalgebra
        (Display.parallelSum S
          (Display.zero : Display (0 : PFunctor.{uA₂, uB}))) S
        (PFunctor.Handler.ofLens
          (PFunctor.Lens.parallelSumZero P :
            PFunctor.Lens (P ∥ (0 : PFunctor.{uA₂, uB})) P))
        (Display.Lens.parallelSumZero S).toHandler
        (Responder.terminal (P := P))
        (Display.Coalgebra.terminal (Display.responder S))) where
  toState state := state.1
  toWitness _ witness := witness.1
  map_step := by
    rintro ⟨left, ⟨⟩⟩ ⟨displayedLeft, ⟨⟩⟩
    have hBase : parallelBehavior left zeroBehavior.{uA₂, uB} =
        (parallel terminal Responder.zero).behavior (left, PUnit.unit) := by
      rw [parallel_behavior, terminal_behavior]
      rfl
    refine displayedTotalStepObj_ext _ _ _ ((mapBehavior_parallel_zero_right left).trans hBase)
      ?_ (heq_of_eq (funext ?_))
    · refine Function.hfunext rfl fun operation _ hOperation => ?_
      cases hOperation
      rcases operation with _ | ⟨⟨⟩⟩ | ⟨_, ⟨⟩⟩
      rfl
    · rintro ⟨⟨_ | ⟨⟨⟩⟩ | ⟨_, ⟨⟩⟩, ⟨⟩⟩, contract⟩
      rfl

private theorem displayedBehavior_parallel_zero_right_presented
    (S : Display.{uA₁, uB, uC₁, uD₁} P)
    (left : PFunctor.M (P ⊸ y.{uA₁, uB}))
    (displayedLeft : Display.M (Display.responder S) left) :
    Display.M.transport
        ((parallelZeroRightUnitorPresentationHom S).behavior_eq
          (left, PUnit.unit) (displayedLeft, PUnit.unit))
        (toDisplayedBehavior
          (Display.parallelSum S
            (Display.zero : Display (0 : PFunctor.{uA₂, uB})))
          (Responder.reindex
            (PFunctor.Handler.ofLens
              (PFunctor.Lens.parallelSumZero P :
                PFunctor.Lens (P ∥ (0 : PFunctor.{uA₂, uB})) P))
            (Responder.terminal (P := P)))
          (Display.M (Display.responder S))
          (Responder.reindexCoalgebra
            (Display.parallelSum S
              (Display.zero : Display (0 : PFunctor.{uA₂, uB}))) S
            (PFunctor.Handler.ofLens
              (PFunctor.Lens.parallelSumZero P :
                PFunctor.Lens (P ∥ (0 : PFunctor.{uA₂, uB})) P))
            (Display.Lens.parallelSumZero S).toHandler
            (Responder.terminal (P := P))
            (Display.Coalgebra.terminal (Display.responder S)))
          left displayedLeft) =
      toDisplayedBehavior
        (Display.parallelSum S
          (Display.zero : Display (0 : PFunctor.{uA₂, uB})))
        (Responder.parallel (Responder.terminal (P := P))
          (Responder.zero : Responder PUnit.{1}
            (0 : PFunctor.{uA₂, uB})))
        (fun state => Display.M (Display.responder S) state.1 × PUnit)
        (parallelCoalgebra (Responder.terminal (P := P))
          (Responder.zero : Responder PUnit.{1}
            (0 : PFunctor.{uA₂, uB}))
          (Display.M (Display.responder S)) (fun _ => PUnit)
          (Display.Coalgebra.terminal (Display.responder S))
          zeroDisplayedCoalgebra)
        (left, PUnit.unit) (displayedLeft, PUnit.unit) :=
  (parallelZeroRightUnitorPresentationHom S).toDisplayedBehavior_naturality
    (left, PUnit.unit) (displayedLeft, PUnit.unit)

/-- Replacing the operational presentation of the empty responder by its
terminal state-free presentation preserves the complete displayed parallel
step.  This is the second presentation map needed by the public right-unit
law: `parallelDisplayedBehavior` uses terminal presentations on both sides,
whereas `parallelZeroRightUnitorPresentationHom` deliberately exposes the raw
empty responder. -/
private def parallelZeroRightTerminalPresentationHom
    (S : Display.{uA₁, uB, uC₁, uD₁} P) :
    PresentationHom
      (Display.parallelSum S
        (Display.zero : Display (0 : PFunctor.{uA₂, uB})))
      (Responder.parallel (Responder.terminal (P := P))
        (Responder.zero : Responder PUnit.{1}
          (0 : PFunctor.{uA₂, uB})))
      (fun state => Display.M (Display.responder S) state.1 × PUnit)
      (parallelCoalgebra (Responder.terminal (P := P))
        (Responder.zero : Responder PUnit.{1}
          (0 : PFunctor.{uA₂, uB}))
        (Display.M (Display.responder S)) (fun _ => PUnit)
        (Display.Coalgebra.terminal (Display.responder S))
        zeroDisplayedCoalgebra)
      (Responder.parallel (Responder.terminal (P := P))
        (Responder.terminal (P := (0 : PFunctor.{uA₂, uB}))))
      (fun state => Display.M (Display.responder S) state.1 ×
        Display.M
          (Display.responder
            (Display.zero : Display (0 : PFunctor.{uA₂, uB})))
          state.2)
      (parallelCoalgebra (Responder.terminal (P := P))
        (Responder.terminal (P := (0 : PFunctor.{uA₂, uB})))
        (Display.M (Display.responder S))
        (Display.M
          (Display.responder
            (Display.zero : Display (0 : PFunctor.{uA₂, uB}))))
        (Display.Coalgebra.terminal (Display.responder S))
        (Display.Coalgebra.terminal
          (Display.responder
            (Display.zero : Display (0 : PFunctor.{uA₂, uB}))))) where
  toState state := (state.1,
    (Responder.zero : Responder PUnit.{1}
      (0 : PFunctor.{uA₂, uB})).behavior state.2)
  toWitness _ witness := (witness.1, zeroDisplayedBehavior)
  map_step := (PresentationHom.parallel PresentationHom.id
    (PresentationHom.toTerminal Display.zero Responder.zero (fun _ => PUnit)
      zeroDisplayedCoalgebra)).map_step

private theorem displayedBehavior_parallel_zero_right_presentation
    (S : Display.{uA₁, uB, uC₁, uD₁} P)
    (left : PFunctor.M (P ⊸ y.{uA₁, uB}))
    (displayedLeft : Display.M (Display.responder S) left) :
    Display.M.transport
        ((parallelZeroRightTerminalPresentationHom S).behavior_eq
          (left, PUnit.unit) (displayedLeft, PUnit.unit))
        (parallelDisplayedBehavior S
          (Display.zero : Display (0 : PFunctor.{uA₂, uB}))
          left displayedLeft
          ((Responder.zero : Responder PUnit.{1}
            (0 : PFunctor.{uA₂, uB})).behavior PUnit.unit)
          zeroDisplayedBehavior) =
      toDisplayedBehavior
        (Display.parallelSum S
          (Display.zero : Display (0 : PFunctor.{uA₂, uB})))
        (Responder.parallel (Responder.terminal (P := P))
          (Responder.zero : Responder PUnit.{1}
            (0 : PFunctor.{uA₂, uB})))
        (fun state => Display.M (Display.responder S) state.1 × PUnit)
        (parallelCoalgebra (Responder.terminal (P := P))
          (Responder.zero : Responder PUnit.{1}
            (0 : PFunctor.{uA₂, uB}))
          (Display.M (Display.responder S)) (fun _ => PUnit)
          (Display.Coalgebra.terminal (Display.responder S))
          zeroDisplayedCoalgebra)
        (left, PUnit.unit) (displayedLeft, PUnit.unit) :=
  (parallelZeroRightTerminalPresentationHom S).toDisplayedBehavior_naturality
    (left, PUnit.unit) (displayedLeft, PUnit.unit)

/-- The displayed left unitor as a displayed map between raw responder
presentations. -/
private def parallelZeroLeftUnitorPresentationHom
    (S : Display.{uA₁, uB, uC₁, uD₁} P) :
    PresentationHom
      (Display.parallelSum
        (Display.zero : Display (0 : PFunctor.{uA₂, uB})) S)
      (Responder.parallel
        (Responder.zero : Responder PUnit.{1}
          (0 : PFunctor.{uA₂, uB}))
        (Responder.terminal (P := P)))
      (fun state => PUnit × Display.M (Display.responder S) state.2)
      (parallelCoalgebra
        (Responder.zero : Responder PUnit.{1}
          (0 : PFunctor.{uA₂, uB}))
        (Responder.terminal (P := P))
        (fun _ => PUnit) (Display.M (Display.responder S))
        zeroDisplayedCoalgebra
        (Display.Coalgebra.terminal (Display.responder S)))
      (Responder.reindex
        (PFunctor.Handler.ofLens
          (PFunctor.Lens.zeroParallelSum P :
            PFunctor.Lens ((0 : PFunctor.{uA₂, uB}) ∥ P) P))
        (Responder.terminal (P := P)))
      (Display.M (Display.responder S))
      (Responder.reindexCoalgebra
        (Display.parallelSum
          (Display.zero : Display (0 : PFunctor.{uA₂, uB})) S) S
        (PFunctor.Handler.ofLens
          (PFunctor.Lens.zeroParallelSum P :
            PFunctor.Lens ((0 : PFunctor.{uA₂, uB}) ∥ P) P))
        (Display.Lens.zeroParallelSum S).toHandler
        (Responder.terminal (P := P))
        (Display.Coalgebra.terminal (Display.responder S))) where
  toState state := state.2
  toWitness _ witness := witness.2
  map_step := by
    rintro ⟨⟨⟩, right⟩ ⟨⟨⟩, displayedRight⟩
    have hBase : parallelBehavior zeroBehavior.{uA₂, uB} right =
        (parallel Responder.zero terminal).behavior (PUnit.unit, right) := by
      rw [parallel_behavior, terminal_behavior]
      rfl
    refine displayedTotalStepObj_ext _ _ _ ((mapBehavior_parallel_zero_left right).trans hBase)
      ?_ (heq_of_eq (funext ?_))
    · refine Function.hfunext rfl fun operation _ hOperation => ?_
      cases hOperation
      rcases operation with ⟨⟨⟩⟩ | _ | ⟨⟨⟩, _⟩
      rfl
    · rintro ⟨⟨⟨⟨⟩⟩ | _ | ⟨⟨⟩, _⟩, ⟨⟩⟩, contract⟩
      rfl

private theorem displayedBehavior_parallel_zero_left_presented
    (S : Display.{uA₁, uB, uC₁, uD₁} P)
    (right : PFunctor.M (P ⊸ y.{uA₁, uB}))
    (displayedRight : Display.M (Display.responder S) right) :
    Display.M.transport
        ((parallelZeroLeftUnitorPresentationHom S).behavior_eq
          (PUnit.unit, right) (PUnit.unit, displayedRight))
        (toDisplayedBehavior
          (Display.parallelSum
            (Display.zero : Display (0 : PFunctor.{uA₂, uB})) S)
          (Responder.reindex
            (PFunctor.Handler.ofLens
              (PFunctor.Lens.zeroParallelSum P :
                PFunctor.Lens ((0 : PFunctor.{uA₂, uB}) ∥ P) P))
            (Responder.terminal (P := P)))
          (Display.M (Display.responder S))
          (Responder.reindexCoalgebra
            (Display.parallelSum
              (Display.zero : Display (0 : PFunctor.{uA₂, uB})) S) S
            (PFunctor.Handler.ofLens
              (PFunctor.Lens.zeroParallelSum P :
                PFunctor.Lens ((0 : PFunctor.{uA₂, uB}) ∥ P) P))
            (Display.Lens.zeroParallelSum S).toHandler
            (Responder.terminal (P := P))
            (Display.Coalgebra.terminal (Display.responder S)))
          right displayedRight) =
      toDisplayedBehavior
        (Display.parallelSum
          (Display.zero : Display (0 : PFunctor.{uA₂, uB})) S)
        (Responder.parallel
          (Responder.zero : Responder PUnit.{1}
            (0 : PFunctor.{uA₂, uB}))
          (Responder.terminal (P := P)))
        (fun state => PUnit × Display.M (Display.responder S) state.2)
        (parallelCoalgebra
          (Responder.zero : Responder PUnit.{1}
            (0 : PFunctor.{uA₂, uB}))
          (Responder.terminal (P := P))
          (fun _ => PUnit) (Display.M (Display.responder S))
          zeroDisplayedCoalgebra
          (Display.Coalgebra.terminal (Display.responder S)))
        (PUnit.unit, right) (PUnit.unit, displayedRight) :=
  (parallelZeroLeftUnitorPresentationHom S).toDisplayedBehavior_naturality
    (PUnit.unit, right) (PUnit.unit, displayedRight)

/-- Presentation change from the raw empty responder on the left to the
terminal empty behavior used by `parallelDisplayedBehavior`. -/
private def parallelZeroLeftTerminalPresentationHom
    (S : Display.{uA₁, uB, uC₁, uD₁} P) :
    PresentationHom
      (Display.parallelSum
        (Display.zero : Display (0 : PFunctor.{uA₂, uB})) S)
      (Responder.parallel
        (Responder.zero : Responder PUnit.{1}
          (0 : PFunctor.{uA₂, uB}))
        (Responder.terminal (P := P)))
      (fun state => PUnit × Display.M (Display.responder S) state.2)
      (parallelCoalgebra
        (Responder.zero : Responder PUnit.{1}
          (0 : PFunctor.{uA₂, uB}))
        (Responder.terminal (P := P))
        (fun _ => PUnit) (Display.M (Display.responder S))
        zeroDisplayedCoalgebra
        (Display.Coalgebra.terminal (Display.responder S)))
      (Responder.parallel
        (Responder.terminal (P := (0 : PFunctor.{uA₂, uB})))
        (Responder.terminal (P := P)))
      (fun state =>
        Display.M
          (Display.responder
            (Display.zero : Display (0 : PFunctor.{uA₂, uB}))) state.1 ×
        Display.M (Display.responder S) state.2)
      (parallelCoalgebra
        (Responder.terminal (P := (0 : PFunctor.{uA₂, uB})))
        (Responder.terminal (P := P))
        (Display.M
          (Display.responder
            (Display.zero : Display (0 : PFunctor.{uA₂, uB}))))
        (Display.M (Display.responder S))
        (Display.Coalgebra.terminal
          (Display.responder
            (Display.zero : Display (0 : PFunctor.{uA₂, uB}))))
        (Display.Coalgebra.terminal (Display.responder S))) where
  toState state :=
    ((Responder.zero : Responder PUnit.{1}
      (0 : PFunctor.{uA₂, uB})).behavior state.1, state.2)
  toWitness _ witness := (zeroDisplayedBehavior, witness.2)
  map_step := (PresentationHom.parallel
    (PresentationHom.toTerminal Display.zero Responder.zero (fun _ => PUnit)
      zeroDisplayedCoalgebra) PresentationHom.id).map_step

private theorem displayedBehavior_parallel_zero_left_presentation
    (S : Display.{uA₁, uB, uC₁, uD₁} P)
    (right : PFunctor.M (P ⊸ y.{uA₁, uB}))
    (displayedRight : Display.M (Display.responder S) right) :
    Display.M.transport
        ((parallelZeroLeftTerminalPresentationHom S).behavior_eq
          (PUnit.unit, right) (PUnit.unit, displayedRight))
        (parallelDisplayedBehavior
          (Display.zero : Display (0 : PFunctor.{uA₂, uB})) S
          ((Responder.zero : Responder PUnit.{1}
            (0 : PFunctor.{uA₂, uB})).behavior PUnit.unit)
          zeroDisplayedBehavior right displayedRight) =
      toDisplayedBehavior
        (Display.parallelSum
          (Display.zero : Display (0 : PFunctor.{uA₂, uB})) S)
        (Responder.parallel
          (Responder.zero : Responder PUnit.{1}
            (0 : PFunctor.{uA₂, uB}))
          (Responder.terminal (P := P)))
        (fun state => PUnit × Display.M (Display.responder S) state.2)
        (parallelCoalgebra
          (Responder.zero : Responder PUnit.{1}
            (0 : PFunctor.{uA₂, uB}))
          (Responder.terminal (P := P))
          (fun _ => PUnit) (Display.M (Display.responder S))
          zeroDisplayedCoalgebra
          (Display.Coalgebra.terminal (Display.responder S)))
        (PUnit.unit, right) (PUnit.unit, displayedRight) :=
  (parallelZeroLeftTerminalPresentationHom S).toDisplayedBehavior_naturality
      (PUnit.unit, right) (PUnit.unit, displayedRight)


/-- Displayed parallel behavior is symmetric after the single canonical
transport along the ordinary braiding law. -/
theorem mapDisplayedBehavior_parallel_comm
    (S : Display.{uA₁, uB, uC₁, uD₁} P)
    (T : Display.{uA₂, uB, uC₂, uD₂} Q)
    (left : PFunctor.M (P ⊸ y.{uA₁, uB}))
    (displayedLeft : Display.M (Display.responder S) left)
    (right : PFunctor.M (Q ⊸ y.{uA₂, uB}))
    (displayedRight : Display.M (Display.responder T) right) :
    Display.M.transport (mapBehavior_parallel_comm left right)
        (mapDisplayedBehavior (Display.Lens.parallelSumComm S T)
          (parallelBehavior right left)
          (parallelDisplayedBehavior T S right displayedRight
            left displayedLeft)) =
      parallelDisplayedBehavior S T left displayedLeft right displayedRight := by
  let f := PFunctor.Handler.ofLens (PFunctor.Lens.parallelSumComm P Q)
  have hReindex := reindexDisplayedBehavior_toDisplayedBehavior f
    (Display.Lens.parallelSumComm S T).toHandler (parallel terminal terminal) _
    (terminalParallelCoalgebra T S) (right, left) (displayedRight, displayedLeft)
  have hComm :=
    displayedBehavior_parallel_comm_presented S T left displayedLeft right displayedRight
  exact (Display.M.transport_trans (reindexBehavior_behavior f _ _) _ _).symm.trans
    ((congrArg _ hReindex).trans hComm)

/-- The empty displayed interface is a right unit for displayed state-free
parallel behavior.  The statement exposes only the canonical ordinary
right-unitor equality; the proof factors through the raw empty-responder
presentation and discharges both presentation changes internally. -/
theorem mapDisplayedBehavior_parallel_zero_right
    (S : Display.{uA₁, uB, uC₁, uD₁} P)
    (left : PFunctor.M (P ⊸ y.{uA₁, uB}))
    (displayedLeft : Display.M (Display.responder S) left) :
    Display.M.transport (mapBehavior_parallel_zero_right left)
        (mapDisplayedBehavior (Display.Lens.parallelSumZero S)
          left displayedLeft) =
      parallelDisplayedBehavior S
        (Display.zero : Display.{uA₂, uB, uC₂, uD₂}
          (0 : PFunctor.{uA₂, uB}))
        left displayedLeft
        ((Responder.zero : Responder PUnit.{1}
          (0 : PFunctor.{uA₂, uB})).behavior PUnit.unit)
        zeroDisplayedBehavior := by
  -- Transported to the raw presentation with `Responder.zero`, both sides are its behavior.
  have hMapped := displayedBehavior_parallel_zero_right_presented.{uA₁, uA₂, uB, uC₁, uD₁,
    uC₂, uD₂, 0, 0} S left displayedLeft
  have hParallel := displayedBehavior_parallel_zero_right_presentation.{uA₁, uA₂, uB, uC₁, uD₁,
    uC₂, uD₂, 0, 0} S left displayedLeft
  exact Display.M.transport_injective _
    ((Display.M.transport_trans _ _ _).trans (hMapped.trans hParallel.symm))

/-- The empty displayed interface is a left unit for displayed state-free
parallel behavior. -/
theorem mapDisplayedBehavior_parallel_zero_left
    (S : Display.{uA₁, uB, uC₁, uD₁} P)
    (right : PFunctor.M (P ⊸ y.{uA₁, uB}))
    (displayedRight : Display.M (Display.responder S) right) :
    Display.M.transport (mapBehavior_parallel_zero_left right)
        (mapDisplayedBehavior (Display.Lens.zeroParallelSum S)
          right displayedRight) =
      parallelDisplayedBehavior
        (Display.zero : Display.{uA₂, uB, uC₂, uD₂}
          (0 : PFunctor.{uA₂, uB})) S
        ((Responder.zero : Responder PUnit.{1}
          (0 : PFunctor.{uA₂, uB})).behavior PUnit.unit)
        zeroDisplayedBehavior right displayedRight := by
  -- Transported to the raw presentation with `Responder.zero`, both sides are its behavior.
  have hMapped := displayedBehavior_parallel_zero_left_presented.{uA₁, uA₂, uB, uC₁, uD₁,
    uC₂, uD₂, 0, 0} S right displayedRight
  have hParallel := displayedBehavior_parallel_zero_left_presentation.{uA₁, uA₂, uB, uC₁, uD₁,
    uC₂, uD₂, 0, 0} S right displayedRight
  exact Display.M.transport_injective _
    ((Display.M.transport_trans _ _ _).trans (hMapped.trans hParallel.symm))

end Responder
end PFunctor
