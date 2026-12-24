/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Display.Parallel.Lens
public import PolyFun.PFunctor.Dynamical.Responder.Parallel.Coherence
public import PolyFun.PFunctor.Dynamical.Responder.Parallel.Presentation

/-!
# Associativity of displayed parallel responder behavior

Displayed parallel behavior (`Responder.parallelDisplayedBehavior`) associates: reindexing the
displayed behavior of `left ∥ (middle ∥ right)` along the displayed associator
`Display.Lens.parallelSumAssoc` gives the displayed behavior of `(left ∥ middle) ∥ right`, after
transport along the state-free law `Responder.mapBehavior_parallel_assoc`. The proof builds the
associator as a displayed presentation homomorphism between explicit three-responder
presentations and then transfers it to the state-free behaviors. These helpers are private.

## Main statements

* `PFunctor.Responder.mapDisplayedBehavior_parallel_assoc`: associativity of displayed
  parallel behavior.
-/

@[expose] public section

universe uA₁ uA₂ uA₃ uB uC₁ uD₁ uC₂ uD₂ uC₃ uD₃ uLift

namespace PFunctor
namespace Responder

variable {P : PFunctor.{uA₁, uB}} {Q : PFunctor.{uA₂, uB}}


/-- The displayed associator is a displayed presentation homomorphism between
the two raw three-responder presentations. -/
private def parallelAssocPresentationHom
    {R : PFunctor.{uA₃, uB}}
    (S : Display.{uA₁, uB, uC₁, uD₁} P)
    (T : Display.{uA₂, uB, uC₂, uD₂} Q)
    (U : Display.{uA₃, uB, uC₃, uD₃} R) :
    PresentationHom
      (Display.parallelSum (Display.parallelSum S T) U)
      (Responder.parallel
        (Responder.parallel (Responder.terminal (P := P))
          (Responder.terminal (P := Q)))
        (Responder.terminal (P := R)))
      (fun state =>
        (Display.M (Display.responder S) state.1.1 ×
          Display.M (Display.responder T) state.1.2) ×
        Display.M (Display.responder U) state.2)
      (parallelCoalgebra
        (Responder.parallel (Responder.terminal (P := P))
          (Responder.terminal (P := Q)))
        (Responder.terminal (P := R))
        (fun state =>
          Display.M (Display.responder S) state.1 ×
            Display.M (Display.responder T) state.2)
        (Display.M (Display.responder U))
        (parallelCoalgebra (Responder.terminal (P := P))
          (Responder.terminal (P := Q))
          (Display.M (Display.responder S))
          (Display.M (Display.responder T))
          (Display.Coalgebra.terminal (Display.responder S))
          (Display.Coalgebra.terminal (Display.responder T)))
        (Display.Coalgebra.terminal (Display.responder U)))
      (Responder.reindex
        (PFunctor.Handler.ofLens (PFunctor.Lens.parallelSumAssoc P Q R))
        (Responder.parallel (Responder.terminal (P := P))
          (Responder.parallel (Responder.terminal (P := Q))
            (Responder.terminal (P := R)))))
      (fun state =>
        Display.M (Display.responder S) state.1 ×
          (Display.M (Display.responder T) state.2.1 ×
            Display.M (Display.responder U) state.2.2))
      (Responder.reindexCoalgebra
        (Display.parallelSum (Display.parallelSum S T) U)
        (Display.parallelSum S (Display.parallelSum T U))
        (PFunctor.Handler.ofLens (PFunctor.Lens.parallelSumAssoc P Q R))
        (Display.Lens.parallelSumAssoc S T U).toHandler
        (Responder.parallel (Responder.terminal (P := P))
          (Responder.parallel (Responder.terminal (P := Q))
            (Responder.terminal (P := R))))
        (parallelCoalgebra (Responder.terminal (P := P))
          (Responder.parallel (Responder.terminal (P := Q))
            (Responder.terminal (P := R)))
          (Display.M (Display.responder S))
          (fun state =>
            Display.M (Display.responder T) state.1 ×
              Display.M (Display.responder U) state.2)
          (Display.Coalgebra.terminal (Display.responder S))
          (parallelCoalgebra (Responder.terminal (P := Q))
            (Responder.terminal (P := R))
            (Display.M (Display.responder T))
            (Display.M (Display.responder U))
            (Display.Coalgebra.terminal (Display.responder T))
            (Display.Coalgebra.terminal (Display.responder U))))) where
  toState state := (state.1.1, (state.1.2, state.2))
  toWitness _ witness := (witness.1.1, (witness.1.2, witness.2))
  map_step := by
    rintro ⟨⟨left, middle⟩, right⟩ ⟨⟨displayedLeft, displayedMiddle⟩, displayedRight⟩
    have hBase := behavior_eq_of_responderMap
      (reindex (.ofLens (PFunctor.Lens.parallelSumAssoc P Q R))
        (parallel terminal (parallel terminal terminal)))
      (parallel (parallel terminal terminal) terminal)
      (fun state => (state.1.1, (state.1.2, state.2)))
      (fun _ operation => by rcases operation with (_ | _ | _) | _ | ⟨_ | _ | _, _⟩ <;> rfl)
      (parallel_next_assoc terminal terminal terminal) ((left, middle), right)
    refine displayedTotalStepObj_ext _ _ _ hBase ?_ (heq_of_eq (funext ?_))
    · refine Function.hfunext rfl fun operation _ hOperation => ?_
      cases hOperation
      rcases operation with (_ | _ | _) | _ | ⟨_ | _ | _, _⟩ <;> rfl
    · rintro ⟨⟨(_ | _ | _) | _ | ⟨_ | _ | _, _⟩, ⟨⟩⟩, contract⟩ <;> rfl

/-- Present a raw right-associated parallel responder by terminalizing its
inner parallel component. -/
private def parallelAssocRightPresentationHom {R : PFunctor.{uA₃, uB}}
    (S : Display.{uA₁, uB, uC₁, uD₁} P) (T : Display.{uA₂, uB, uC₂, uD₂} Q)
    (U : Display.{uA₃, uB, uC₃, uD₃} R) :=
  PresentationHom.parallel
    (PresentationHom.id (S := S)
      (source := Responder.terminal (P := P))
      (SourceWitness := Display.M (Display.responder S))
      (displayedSource := Display.Coalgebra.terminal (Display.responder S)))
    (PresentationHom.toTerminal (Display.parallelSum T U)
      (Responder.parallel (Responder.terminal (P := Q))
        (Responder.terminal (P := R)))
      (fun state => Display.M (Display.responder T) state.1 ×
        Display.M (Display.responder U) state.2)
      (parallelCoalgebra (Responder.terminal (P := Q))
        (Responder.terminal (P := R))
        (Display.M (Display.responder T))
        (Display.M (Display.responder U))
        (Display.Coalgebra.terminal (Display.responder T))
        (Display.Coalgebra.terminal (Display.responder U))))

/-- Present a raw left-associated parallel responder by terminalizing its
inner parallel component. -/
private def parallelAssocLeftPresentationHom {R : PFunctor.{uA₃, uB}}
    (S : Display.{uA₁, uB, uC₁, uD₁} P) (T : Display.{uA₂, uB, uC₂, uD₂} Q)
    (U : Display.{uA₃, uB, uC₃, uD₃} R) :=
  PresentationHom.parallel
    (PresentationHom.toTerminal (Display.parallelSum S T)
      (Responder.parallel (Responder.terminal (P := P))
        (Responder.terminal (P := Q)))
      (fun state => Display.M (Display.responder S) state.1 ×
        Display.M (Display.responder T) state.2)
      (parallelCoalgebra (Responder.terminal (P := P))
        (Responder.terminal (P := Q))
        (Display.M (Display.responder S))
        (Display.M (Display.responder T))
        (Display.Coalgebra.terminal (Display.responder S))
        (Display.Coalgebra.terminal (Display.responder T))))
    (PresentationHom.id (S := U)
      (source := Responder.terminal (P := R))
      (SourceWitness := Display.M (Display.responder U))
      (displayedSource := Display.Coalgebra.terminal (Display.responder U)))

/-- Displayed parallel behavior associates after the single canonical
transport along the ordinary associator law. -/
theorem mapDisplayedBehavior_parallel_assoc
    {R : PFunctor.{uA₃, uB}}
    (S : Display.{uA₁, uB, uC₁, uD₁} P)
    (T : Display.{uA₂, uB, uC₂, uD₂} Q)
    (U : Display.{uA₃, uB, uC₃, uD₃} R)
    (left : PFunctor.M (P ⊸ y.{uA₁, uB})) (displayedLeft : Display.M (Display.responder S) left)
    (middle : PFunctor.M (Q ⊸ y.{uA₂, uB}))
    (displayedMiddle : Display.M (Display.responder T) middle)
    (right : PFunctor.M (R ⊸ y.{uA₃, uB}))
    (displayedRight : Display.M (Display.responder U) right) :
    Display.M.transport (mapBehavior_parallel_assoc left middle right)
        (mapDisplayedBehavior (Display.Lens.parallelSumAssoc S T U)
          (parallelBehavior left (parallelBehavior middle right))
          (parallelDisplayedBehavior S (Display.parallelSum T U)
            left displayedLeft (parallelBehavior middle right)
            (parallelDisplayedBehavior T U middle displayedMiddle
              right displayedRight))) =
      parallelDisplayedBehavior (Display.parallelSum S T) U
        (parallelBehavior left middle)
        (parallelDisplayedBehavior S T left displayedLeft middle displayedMiddle)
        right displayedRight := by
  let associator := Display.Lens.parallelSumAssoc S T U
  let rightHom := parallelAssocRightPresentationHom S T U
  let leftHom := parallelAssocLeftPresentationHom S T U
  let assocHom := (reindexPresentationHom _ associator.toHandler _ _ _).comp
    (parallelAssocPresentationHom S T U)
  let leftState := ((left, middle), right)
  let leftWitness := ((displayedLeft, displayedMiddle), displayedRight)
  have hRight := rightHom.toDisplayedBehavior_naturality (left, (middle, right))
    (displayedLeft, (displayedMiddle, displayedRight))
  have hLeft := leftHom.toDisplayedBehavior_naturality leftState leftWitness
  have hAssoc := assocHom.toDisplayedBehavior_naturality leftState leftWitness
  -- Both sides, transported to the raw left-associated presentation, are its displayed behavior.
  have hMapped := (mapDisplayedBehavior_transport associator _ _).trans
    (congrArg (mapDisplayedBehavior associator _) hRight)
  have hSource := (Display.M.transport_trans _ (assocHom.behavior_eq leftState leftWitness)
    _).symm.trans ((congrArg _ hMapped).trans hAssoc)
  exact Display.M.transport_injective (leftHom.behavior_eq leftState leftWitness)
    ((Display.M.transport_trans _ _ _).trans (hSource.trans hLeft.symm))

end Responder
end PFunctor
