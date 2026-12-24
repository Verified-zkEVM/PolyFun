/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Display.M
public import PolyFun.PFunctor.Dynamical.Responder.Reindex
public import PolyFun.PFunctor.Dynamical.Simulation

/-!
# State-free responder behavior

The state-free behavior of a responder for `P` is an element of the terminal coalgebra
`M (P ⊸ y)`: the tree that records the answers the responder gives along every sequence of
queries, with the states forgotten. Each responder state `state` of `R` has the behavior
`R.behavior state`.

A display `S` over `P` attaches precondition and postcondition data to queries and answers.
A proof-relevant responder coalgebra produces a successor-state witness for each state
witness, query, and precondition witness. See
`PolyFun/PFunctor/Dynamical/Responder/Display.lean`. Given such a coalgebra,
`Display.Coalgebra.toM` maps a state and its witness into the greatest displayed fixed point
over the state's behavior:

```text
Display.M (Display.responder S) (R.behavior state).
```

This file also reindexes state-free behaviors along free handlers, with and without the
displayed data.

## Main definitions

* `PFunctor.Display.Coalgebra.toM`: the state-free displayed behavior of a state and its
  witness.
* `PFunctor.Responder.terminal`: the responder whose states are state-free behaviors.
* `PFunctor.Responder.respondDisplayed`: one displayed step of a displayed behavior, which takes
  a query and a precondition witness to postcondition data and a displayed continuation.
* `PFunctor.Responder.toDisplayedBehavior`: `Display.Coalgebra.toM` for a responder.
* `PFunctor.Responder.reindexBehavior`: reindex a state-free behavior along a free handler
  `Handler (FreeM Q) P`.
* `PFunctor.Responder.reindexDisplayedBehavior`: reindex displayed behavior along a displayed
  free handler.

## Main statements

* `PFunctor.Responder.behavior_eq_of_responderMap`: a map of responder states that preserves
  answers and next states preserves behavior.
* `PFunctor.Responder.respondDisplayed_bisim`: two displayed behaviors over the same ordinary
  behavior are equal if a bisimulation matches their postcondition evidence and continuations.
* `PFunctor.Responder.reindexBehavior_comp`: with the same response universe for the source
  and intermediate interfaces, successive reindexing agrees with reindexing by the composite.
* `PFunctor.Responder.reindexDisplayedBehavior_comp`: the displayed composition law, with
  transport along the ordinary composition law.

## Implementation notes

The displayed fixed point is not a `Function.Fiber` of a forgetful M-map. There is only a
covariant chart from the total responder display to the base responder polynomial: a bare query
cannot supply the precondition witness that the displayed child needs. `Display.M` keeps that
branching instead of assuming a lens that does not exist.

Structural state-free reindexing keeps the source and target interface universes independent.
Only its composition laws keep the constraint of `FreeM.liftM` that the source and intermediate
response universes are equal.

## References

Aberlé [Abe26]; see `REFERENCES.md`.
-/

@[expose] public section

universe uA uA' uA'' uB uB' uC uD uC' uD' uC'' uD'' uE uF uS

namespace PFunctor

namespace M

variable {P : PFunctor.{uA, uB}}

/-- The terminal `P`-coalgebra as a dynamical system whose states are
state-free behaviors. -/
def terminalSystem : DynSystem (PFunctor.M P) P :=
  (fun tree => tree.head) ⇆ (fun tree => tree.children)

@[simp]
theorem terminalSystem_out (tree : PFunctor.M P) : terminalSystem.out tree = PFunctor.M.dest tree :=
  rfl

@[simp]
theorem terminalSystem_behavior (tree : PFunctor.M P) : terminalSystem.behavior tree = tree :=
  PFunctor.M.corec_dest tree

end M

namespace Display
namespace Coalgebra

variable {P : PFunctor.{uA, uB}}
variable {S : Display.{uA, uB, uC, uD} P}
variable {State : Type uS}

/-- States presenting a fixed ordinary behavior, together with their current
displayed witness.  This is the indexed seed family used to quotient a state
presentation through terminal displayed semantics. -/
def Presented (system : DynSystem State P) (F : State → Type uF)
    (tree : PFunctor.M P) : Type (max uS uF) :=
  Σ state : State, PLift (system.behavior state = tree) × F state

/-- One displayed step on behavior-indexed presentation states. -/
def presentedStep (system : DynSystem State P) (F : State → Type uF)
    (displayed : Display.Coalgebra S system.out F)
    (tree : PFunctor.M P) :
    Presented system F tree →
      S.Obj (Presented system F) (PFunctor.M.dest tree)
  | ⟨state, ⟨behaviorEq⟩, witness⟩ => by
      subst tree
      rw [DynSystem.dest_behavior]
      exact
          ⟨(displayed state witness).1, fun direction displayedDirection =>
          ⟨system.update state direction, ⟨rfl⟩,
            (displayed state witness).2 direction displayedDirection⟩⟩

/-- Map a proof-relevant state presentation into its state-free displayed
behavior.  Distinct or unreachable presentation states are intentionally
identified when they generate the same coinductive evidence. -/
def toM (system : DynSystem State P) (F : State → Type uF)
    (displayed : Display.Coalgebra S system.out F)
    (state : State) (witness : F state) :
    Display.M S (system.behavior state) :=
  Display.M.corec (Presented system F)
    (presentedStep system F displayed) (system.behavior state)
    ⟨state, ⟨rfl⟩, witness⟩

/-- The first unfolding of state-free displayed semantics. -/
theorem dest_toM (system : DynSystem State P) (F : State → Type uF)
    (displayed : Display.Coalgebra S system.out F)
    (state : State) (witness : F state) :
    Display.M.dest (toM system F displayed state witness) =
      Display.Obj.map
        (fun tree presentation =>
          Display.M.corec (Presented system F)
            (presentedStep system F displayed) tree presentation)
        (PFunctor.M.dest (system.behavior state))
        (presentedStep system F displayed (system.behavior state)
          ⟨state, ⟨rfl⟩, witness⟩) :=
  Display.M.dest_corec _ _ _ _

/-- The destructor is the canonical displayed coalgebra on terminal behavior
states. -/
def terminal (S : Display.{uA, uB, uC, uD} P) :
    Display.Coalgebra S (PFunctor.M.terminalSystem (P := P)).out
      (Display.M S) :=
  fun _ displayedTree => Display.M.dest displayedTree

end Coalgebra
end Display

namespace Responder

private theorem transport_ihom_direction_fst
    {R : PFunctor.{uA'', uB}}
    {leftSection rightSection : (R ⊸ y.{uA'', uB}).A}
    (h : leftSection = rightSection)
    (direction : (R ⊸ y.{uA'', uB}).B leftSection) :
    ((h ▸ direction : (R ⊸ y.{uA'', uB}).B rightSection)).1 =
      direction.1 := by
  cases h
  rfl

/-- A map of responder states preserving answers and next states preserves
the complete coinductive behavior. -/
theorem behavior_eq_of_responderMap
    {R : PFunctor.{uA'', uB}}
    {State₁ : Type uC''} {State₂ : Type uD''}
    (left : Responder State₁ R) (right : Responder State₂ R)
    (mapState : State₂ → State₁)
    (answer_eq : ∀ state operation,
      left.answer (mapState state) operation = right.answer state operation)
    (next_eq : ∀ state operation,
      left.next (mapState state) operation =
        mapState (right.next state operation))
    (state : State₂) :
    left.behavior (mapState state) = right.behavior state := by
  refine congrFun
    (DynSystem.behavior_unique right (fun current => left.behavior (mapState current)) ?_) state
  intro current
  rw [DynSystem.dest_behavior]
  exact congrArg₂
    (fun answer next =>
      (.mk (sectionLens answer) fun direction => left.behavior (next direction.1) :
        (R ⊸ y).Obj _))
    (funext (answer_eq current)) (funext (next_eq current))

variable {P : PFunctor.{uA, uB}}
variable {Q : PFunctor.{uA', uB'}}
variable {State : Type uS}

/-- The canonical responder whose states are state-free responder behaviors. -/
def terminal : Responder (PFunctor.M (P ⊸ y.{uA, uB})) P :=
  PFunctor.M.terminalSystem

@[simp]
theorem terminal_behavior (tree : PFunctor.M (P ⊸ y.{uA, uB})) : terminal.behavior tree = tree :=
  PFunctor.M.terminalSystem_behavior tree

/-- The child of a presented responder behavior after a query is the behavior
of the presented responder's next state. -/
theorem behavior_child (R : Responder State P) (state : State) (query : P.A) :
    PFunctor.M.children (R.behavior state) ⟨query, PUnit.unit⟩ =
      R.behavior (R.next state query) :=
  rfl

@[simp]
theorem terminal_answer_behavior (R : Responder State P) (state : State) (query : P.A) :
    (terminal (P := P)).answer (R.behavior state) query =
      R.answer state query :=
  rfl

@[simp]
theorem terminal_next_behavior (R : Responder State P) (state : State) (query : P.A) :
    (terminal (P := P)).next (R.behavior state) query =
      R.behavior (R.next state query) :=
  rfl

/-- Executing a finite program on terminal state-free behavior preserves the
ordinary result and replaces the final presentation state by its behavior. -/
theorem runFree_terminal (R : Responder State Q)
    {E : Type uE} (program : FreeM Q E) (state : State) :
    (terminal (P := Q)).runFree program (R.behavior state) =
      let result := R.runFree program state
      ⟨result.1, R.behavior result.2⟩ := by
  induction program generalizing state with
  | pure value => rfl
  | lift_bind query next ih => exact ih (R.answer state query) (R.next state query)

/-! ## Coinductive displayed response -/

/-- Destructor equivalence for one displayed responder observation.

This is the intrinsic form of Aberlé's coinductive `DepMealy.appD`: a query and
precondition witness produce postcondition data and a displayed continuation
over the selected ordinary behavior child. -/
def respondDisplayedEquiv
    (S : Display.{uA, uB, uC, uD} P)
    (behavior : PFunctor.M (P ⊸ y.{uA, uB})) :
    Display.M (Display.responder S) behavior ≃
      ((query : P.A) → (precondition : S.position query) →
        S.direction query precondition
            (behavior.head.toFunB query PUnit.unit) ×
          Display.M (Display.responder S)
            (behavior.children ⟨query, PUnit.unit⟩)) where
  toFun displayedBehavior := fun query precondition =>
    ⟨displayedBehavior.head query precondition,
      displayedBehavior.child ⟨query, PUnit.unit⟩ precondition⟩
  invFun obligation := Display.M.mk
    ⟨fun query precondition => (obligation query precondition).1, fun
      | ⟨query, PUnit.unit⟩, precondition =>
          (obligation query precondition).2⟩
  left_inv displayedBehavior := Display.M.mk_dest displayedBehavior
  right_inv _ := rfl

/-- Apply one coinductive displayed responder step. -/
def respondDisplayed
    (S : Display.{uA, uB, uC, uD} P)
    {behavior : PFunctor.M (P ⊸ y.{uA, uB})}
    (displayedBehavior : Display.M (Display.responder S) behavior)
    (query : P.A) (precondition : S.position query) :=
  respondDisplayedEquiv S behavior displayedBehavior query precondition

@[simp]
theorem respondDisplayed_post
    (S : Display.{uA, uB, uC, uD} P)
    {behavior : PFunctor.M (P ⊸ y.{uA, uB})}
    (displayedBehavior : Display.M (Display.responder S) behavior)
    (query : P.A) (precondition : S.position query) :
    (respondDisplayed S displayedBehavior query precondition).1 =
      displayedBehavior.head query precondition :=
  rfl

@[simp]
theorem respondDisplayed_next
    (S : Display.{uA, uB, uC, uD} P)
    {behavior : PFunctor.M (P ⊸ y.{uA, uB})}
    (displayedBehavior : Display.M (Display.responder S) behavior)
    (query : P.A) (precondition : S.position query) :
    (respondDisplayed S displayedBehavior query precondition).2 =
      displayedBehavior.child ⟨query, PUnit.unit⟩ precondition :=
  rfl

/-- Transporting a displayed behavior transports its complete dependent
`respondDisplayed` observation. This function-level form avoids exposing casts
in the postcondition and continuation projections separately. -/
theorem respondDisplayedEquiv_transport
    (S : Display.{uA, uB, uC, uD} P)
    {left right : PFunctor.M (P ⊸ y.{uA, uB})}
    (h : left = right)
    (displayedBehavior : Display.M (Display.responder S) left) :
    respondDisplayedEquiv S right (Display.M.transport h displayedBehavior) =
      h ▸ respondDisplayedEquiv S left displayedBehavior := by
  cases h
  rfl

/-- A cast-free, observation-shaped bisimulation for displayed responder
behaviors. Related values return the same evidence for every query and
precondition and have related answer-selected continuations. -/
def IsDisplayedResponseBisimulation
    (S : Display.{uA, uB, uC, uD} P)
    (R : (behavior : PFunctor.M (P ⊸ y.{uA, uB})) →
      Display.M (Display.responder S) behavior →
      Display.M (Display.responder S) behavior → Prop) : Prop :=
  ∀ behavior left right, R behavior left right →
    ∀ query precondition,
      (respondDisplayed S left query precondition).1 =
          (respondDisplayed S right query precondition).1 ∧
        R (behavior.children ⟨query, PUnit.unit⟩)
          (respondDisplayed S left query precondition).2
          (respondDisplayed S right query precondition).2

/-- Observation-shaped responder bisimulation implies equality. -/
theorem respondDisplayed_bisim
    (S : Display.{uA, uB, uC, uD} P)
    (R : (behavior : PFunctor.M (P ⊸ y.{uA, uB})) →
      Display.M (Display.responder S) behavior →
      Display.M (Display.responder S) behavior → Prop)
    (hR : IsDisplayedResponseBisimulation S R)
    {behavior : PFunctor.M (P ⊸ y.{uA, uB})}
    {left right : Display.M (Display.responder S) behavior}
    (h : R behavior left right) : left = right := by
  refine Display.M.bisim R (fun current currentLeft currentRight hCurrent => ?_) h
  have hHead : currentLeft.head = currentRight.head := funext₂ fun query precondition =>
    (hR current currentLeft currentRight hCurrent query precondition).1
  refine ⟨currentLeft.head, currentLeft.child, currentRight.child, rfl, ?_,
    fun ⟨query, _⟩ precondition =>
      (hR current currentLeft currentRight hCurrent query precondition).2⟩
  rw [hHead]
  rfl

/-- Turn a responder state and its current witness into the corresponding
state-free displayed behavior. -/
def toDisplayedBehavior
    (S : Display.{uA, uB, uC, uD} P)
    (R : Responder State P) (I : State → Type uF)
    (displayedR : Display.Coalgebra (Display.responder S) R.out I)
    (state : State) (witness : I state) :
    Display.M (Display.responder S) (R.behavior state) :=
  Display.Coalgebra.toM R I displayedR state witness

/-- The postcondition component of state-free `respondDisplayed` is exactly the
local displayed responder-coalgebra obligation. -/
theorem respondDisplayed_toDisplayedBehavior_post
    (S : Display.{uA, uB, uC, uD} P)
    (R : Responder State P) (I : State → Type uF)
    (displayedR : Display.Coalgebra (Display.responder S) R.out I)
    (state : State) (witness : I state)
    (query : P.A) (precondition : S.position query) :
    (respondDisplayed S (toDisplayedBehavior S R I displayedR state witness)
      query precondition).1 =
      ((Display.responderCoalgebraEquiv S R I) displayedR
        state witness query precondition).1 :=
  rfl

/-- The continuation component of state-free `respondDisplayed`, transported
along the ordinary behavior-child equation, is the displayed behavior generated
from the locally preserved next-state witness. -/
theorem respondDisplayed_toDisplayedBehavior_next
    (S : Display.{uA, uB, uC, uD} P)
    (R : Responder State P) (I : State → Type uF)
    (displayedR : Display.Coalgebra (Display.responder S) R.out I)
    (state : State) (witness : I state)
    (query : P.A) (precondition : S.position query) :
    Display.M.transport (behavior_child R state query)
        (respondDisplayed S (toDisplayedBehavior S R I displayedR state witness)
          query precondition).2 =
      toDisplayedBehavior S R I displayedR (R.next state query)
        ((Display.responderCoalgebraEquiv S R I) displayedR
          state witness query precondition).2 :=
  rfl

/-- Executing a displayed finite program against a state-free behavior
presented by a displayed responder agrees with executing it against the
presenting responder, and presents the resulting final witness again. -/
theorem runFreeDisplayed_toDisplayedBehavior
    (S : Display.{uA, uB, uC, uD} P)
    (R : Responder State P) (I : State → Type uF)
    (displayedR : Display.Coalgebra (Display.responder S) R.out I)
    {E : Type uE} {F : E → Type uC'}
    (program : FreeM P E)
    (displayedProgram :
      FreeM.Displayed (S.toDisplayedAlgebra F) program)
    (state : State) (witness : I state) :
    transportRunEvidence F (Display.M (Display.responder S))
        (runFree_terminal R program state)
        (runFreeDisplayed S (Responder.terminal (P := P))
          (Display.Coalgebra.terminal (Display.responder S))
          displayedProgram (R.behavior state)
          (toDisplayedBehavior S R I displayedR state witness)) =
      let result := R.runFree program state
      let evidence :=
        runFreeDisplayed S R displayedR displayedProgram state witness
      ⟨evidence.1,
        toDisplayedBehavior S R I displayedR result.2 evidence.2⟩ := by
  induction program generalizing state with
  | pure value => rfl
  | lift_bind query next ih =>
      obtain ⟨precondition, displayedNext⟩ := displayedProgram
      let evidence :=
        Display.responderCoalgebraEquiv S R I displayedR state witness query precondition
      exact ih (R.answer state query) (displayedNext (R.answer state query) evidence.1)
        (R.next state query) evidence.2

/-- Reindex a state-free responder behavior by using it as the state of the
terminal responder and applying ordinary responder reindexing. -/
def reindexBehavior (f : Handler (FreeM Q) P)
    (behavior : PFunctor.M (Q ⊸ y.{uA', uB'})) :
    PFunctor.M (P ⊸ y.{uA, uB}) :=
  (Responder.reindex f (Responder.terminal (P := Q))).behavior behavior

/-- State-free behavior reindexing is invariant under equality of its free
handler. -/
theorem reindexBehavior_congr {f g : Handler (FreeM Q) P} (h : f = g)
    (behavior : PFunctor.M (Q ⊸ y.{uA', uB'})) :
    reindexBehavior f behavior = reindexBehavior g behavior :=
  congrArg (fun handler => reindexBehavior handler behavior) h

/-- The state-free reindexing of a presented behavior agrees with reindexing
the presenting responder first. -/
theorem reindexBehavior_behavior (f : Handler (FreeM Q) P)
    (R : Responder State Q) (state : State) :
    reindexBehavior f (R.behavior state) =
      (Responder.reindex f R).behavior state :=
  behavior_eq_of_responderMap (Responder.reindex f Responder.terminal) (Responder.reindex f R)
    R.behavior
    (fun current query => congrArg Prod.fst (runFree_terminal R (f query) current))
    (fun current query => congrArg Prod.snd (runFree_terminal R (f query) current)) state

@[simp]
theorem reindexBehavior_id (behavior : PFunctor.M (P ⊸ y.{uA, uB})) :
    reindexBehavior (Handler.id P) behavior = behavior := by
  rw [reindexBehavior, Responder.reindex_id, terminal_behavior]

/-- State-free responder reindexing is contravariantly functorial in the
same categorical composition order as state-presented reindexing. -/
theorem reindexBehavior_comp
    {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA', uB}}
    {RPoly : PFunctor.{uA'', uB'}}
    (second : Handler (FreeM RPoly) Q)
    (first : Handler (FreeM Q) P)
    (behavior : PFunctor.M (RPoly ⊸ y.{uA'', uB'})) :
    reindexBehavior first (reindexBehavior second behavior) =
      reindexBehavior (second.comp first) behavior :=
  (reindexBehavior_behavior first (Responder.reindex second Responder.terminal) behavior).trans
    (congrArg (fun R => R.behavior behavior)
      (Responder.reindex_comp second first Responder.terminal))

/-- Reindex state-free proof-relevant responder behavior through a displayed
free handler.  The construction is the state-free semantics of
`Responder.reindexCoalgebra`, evaluated at the canonical terminal responder. -/
def reindexDisplayedBehavior
    (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{uA', uB', uC', uD'} Q)
    (f : Handler (FreeM Q) P)
    (displayedF : Display.Handler S T f)
    (behavior : PFunctor.M (Q ⊸ y.{uA', uB'}))
    (displayedBehavior : Display.M (Display.responder T) behavior) :
    Display.M (Display.responder S) (reindexBehavior f behavior) :=
  toDisplayedBehavior S
    (Responder.reindex f (Responder.terminal (P := Q)))
    (Display.M (Display.responder T))
    (Responder.reindexCoalgebra S T f displayedF
      (Responder.terminal (P := Q))
      (Display.Coalgebra.terminal (Display.responder T)))
    behavior displayedBehavior

/-- Displayed state-free reindexing is invariant under simultaneous transport
of the base handler and its displayed lift.  The sole output transport is the
canonical equality of the underlying ordinary behaviors. -/
theorem reindexDisplayedBehavior_congr
    (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{uA', uB', uC', uD'} Q)
    {f g : Handler (FreeM Q) P} (h : f = g)
    (displayedF : Display.Handler S T f)
    (displayedG : Display.Handler S T g)
    (displayedEq : Display.Handler.transport h displayedF = displayedG)
    (behavior : PFunctor.M (Q ⊸ y.{uA', uB'}))
    (displayedBehavior : Display.M (Display.responder T) behavior) :
    Display.M.transport (reindexBehavior_congr h behavior)
        (reindexDisplayedBehavior S T f displayedF
          behavior displayedBehavior) =
      reindexDisplayedBehavior S T g displayedG behavior displayedBehavior := by
  subst h displayedEq
  rfl

/-- The postcondition returned by one state-free displayed reindexing step is
exactly the postcondition produced by executing the displayed handler program
against the target displayed behavior. -/
theorem respondDisplayed_reindexDisplayedBehavior_post
    (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{uA', uB', uC', uD'} Q)
    (f : Handler (FreeM Q) P)
    (displayedF : Display.Handler S T f)
    (behavior : PFunctor.M (Q ⊸ y.{uA', uB'}))
    (displayedBehavior : Display.M (Display.responder T) behavior)
    (query : P.A) (precondition : S.position query) :
    (respondDisplayed S
      (reindexDisplayedBehavior S T f displayedF behavior displayedBehavior)
      query precondition).1 =
      (runFreeDisplayed T (Responder.terminal (P := Q))
        (Display.Coalgebra.terminal (Display.responder T))
        (displayedF query precondition) behavior displayedBehavior).1 :=
  rfl

/-- The continuation returned by one state-free displayed reindexing step is
the recursively reindexed target continuation produced by displayed program
execution, after the canonical ordinary behavior-child transport. -/
theorem respondDisplayed_reindexDisplayedBehavior_next
    (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{uA', uB', uC', uD'} Q)
    (f : Handler (FreeM Q) P)
    (displayedF : Display.Handler S T f)
    (behavior : PFunctor.M (Q ⊸ y.{uA', uB'}))
    (displayedBehavior : Display.M (Display.responder T) behavior)
    (query : P.A) (precondition : S.position query) :
    let result := (Responder.terminal (P := Q)).runFree (f query) behavior
    let displayedResult :=
      runFreeDisplayed T (Responder.terminal (P := Q))
        (Display.Coalgebra.terminal (Display.responder T))
        (displayedF query precondition) behavior displayedBehavior
    Display.M.transport
        (behavior_child
          (Responder.reindex f (Responder.terminal (P := Q))) behavior query)
        (respondDisplayed S
          (reindexDisplayedBehavior S T f displayedF behavior displayedBehavior)
          query precondition).2 =
      reindexDisplayedBehavior S T f displayedF result.2 displayedResult.2 :=
  rfl

/-- State-free displayed behavior reindexing preserves identity handlers,
after the canonical equality of the underlying ordinary behaviors. -/
theorem reindexDisplayedBehavior_id
    (S : Display.{uA, uB, uC, uD} P)
    (behavior : PFunctor.M (P ⊸ y.{uA, uB}))
    (displayedBehavior : Display.M (Display.responder S) behavior) :
    Display.M.transport (reindexBehavior_id behavior)
        (reindexDisplayedBehavior S S (Handler.id P)
          (Display.Handler.id S) behavior displayedBehavior) =
      displayedBehavior := by
  refine respondDisplayed_bisim S
    (fun current left right => left = Display.M.transport (reindexBehavior_id current)
      (reindexDisplayedBehavior S S (Handler.id P) (Display.Handler.id S) current right))
    ?_ rfl
  rintro current _ right rfl query precondition
  have respond_transport {tree} (h : tree = current)
      (displayed : Display.M (Display.responder S) tree) :
      (respondDisplayed S (displayed.transport h) query precondition).1 ≍
          (respondDisplayed S displayed query precondition).1 ∧
        (respondDisplayed S (displayed.transport h) query precondition).2 =
          Display.M.transport (congrArg (·.children ⟨query, PUnit.unit⟩) h)
            (respondDisplayed S displayed query precondition).2 := by
    subst h
    exact ⟨.rfl, rfl⟩
  exact ⟨eq_of_heq (respond_transport _ _).1, (respond_transport _ _).2⟩

/-- The shape equality behind `reindexDisplayedBehavior_comp`: reindexing in two steps and by the
displayed Kleisli composite answers every displayed query with the same evidence. -/
private theorem reindexDisplayedBehavior_comp_head
    {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA', uB}}
    {RPoly : PFunctor.{uA'', uB'}}
    (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{uA', uB, uC', uD'} Q)
    (U : Display.{uA'', uB', uC'', uD''} RPoly)
    (second : Handler (FreeM RPoly) Q)
    (dsecond : Display.Handler T U second)
    (first : Handler (FreeM Q) P)
    (dfirst : Display.Handler S T first)
    (current : PFunctor.M (RPoly ⊸ y.{uA'', uB'}))
    (displayed : Display.M (Display.responder U) current) :
    (⟨reindexBehavior first (reindexBehavior second current),
        (reindexDisplayedBehavior S T first dfirst (reindexBehavior second current)
          (reindexDisplayedBehavior T U second dsecond current displayed)).head⟩ :
      Σ tree, (Display.responder S).position tree.head) =
    ⟨reindexBehavior (second.comp first) current,
      (reindexDisplayedBehavior S U (second.comp first)
        (dsecond.comp dfirst) current displayed).head⟩ := by
  let middle := reindexDisplayedBehavior T U second dsecond
    current displayed
  let sequential := reindexDisplayedBehavior S T first dfirst
    (reindexBehavior second current) middle
  let composite := reindexDisplayedBehavior S U (second.comp first)
    (dsecond.comp dfirst) current displayed
  apply Sigma.ext (reindexBehavior_comp second first current)
  apply Function.hfunext rfl
  intro query query' hQuery
  cases hQuery
  apply Function.hfunext rfl
  intro precondition precondition' hPrecondition
  cases hPrecondition
  let terminalR := Responder.terminal (P := RPoly)
  let terminalD := Display.Coalgebra.terminal (Display.responder U)
  let leftObligation :=
    (Display.responderCoalgebraEquiv S
      (Responder.reindex first (Responder.reindex second terminalR))
      (Display.M (Display.responder U)))
      (Responder.reindexCoalgebra S T first dfirst
        (Responder.reindex second terminalR)
        (Responder.reindexCoalgebra T U second dsecond terminalR terminalD))
      current displayed query precondition
  let rightObligation :=
    (Display.responderCoalgebraEquiv S
      (Responder.reindex (second.comp first) terminalR)
      (Display.M (Display.responder U)))
      (Responder.reindexCoalgebra S U (second.comp first)
        (dsecond.comp dfirst) terminalR terminalD)
      current displayed query precondition
  let runEq := runFree_reindex second terminalR (first query) current
  have hObligation :
      transportRunEvidence (S.direction query precondition)
          (Display.M (Display.responder U)) runEq leftObligation =
        rightObligation := reindexCoalgebra_comp_obligation S T U
    first dfirst second dsecond (Responder.terminal (P := RPoly))
    (Display.Coalgebra.terminal (Display.responder U))
    current displayed query precondition
  let leftResult := (Responder.reindex second terminalR).runFree
    (first query) current
  let rightResult := terminalR.runFree ((first query).liftM second) current
  let Evidence := fun result :
      P.B query × PFunctor.M (RPoly ⊸ y.{uA'', uB'}) =>
    S.direction query precondition result.1 ×
      Display.M (Display.responder U) result.2
  have hSigma :
      (⟨leftResult, leftObligation⟩ : Σ result, Evidence result) =
        ⟨rightResult, rightObligation⟩ := by
    apply Sigma.ext runEq
    exact (transportRunEvidence_heq _ _ runEq leftObligation).symm.trans
      (heq_of_eq hObligation)
  have hPost : leftObligation.1 ≍ rightObligation.1 :=
    congr_arg_heq (fun result : Σ result, Evidence result =>
      result.2.1) hSigma
  let secondR := Responder.reindex second terminalR
  let secondD := Responder.reindexCoalgebra T U second dsecond
    terminalR terminalD
  let outerResult := (Responder.terminal (P := Q)).runFree
    (first query) (reindexBehavior second current)
  let stateRun := secondR.runFree (first query) current
  let presentedResult :
      P.B query × PFunctor.M (Q ⊸ y.{uA', uB}) :=
    ⟨stateRun.1, secondR.behavior stateRun.2⟩
  let outerEvidence := runFreeDisplayed T
    (Responder.terminal (P := Q))
    (Display.Coalgebra.terminal (Display.responder T))
    (dfirst query precondition) (reindexBehavior second current) middle
  let mappedStateEvidence :
      S.direction query precondition presentedResult.1 ×
        Display.M (Display.responder T)
          presentedResult.2 :=
    ⟨leftObligation.1,
      toDisplayedBehavior T secondR (Display.M (Display.responder U))
        secondD stateRun.2 leftObligation.2⟩
  let presentationEq := runFree_terminal secondR (first query) current
  have hPresentation :
      transportRunEvidence (S.direction query precondition)
          (Display.M (Display.responder T)) presentationEq outerEvidence =
        mappedStateEvidence := by
    have h := runFreeDisplayed_toDisplayedBehavior T secondR
      (Display.M (Display.responder U)) secondD
      (first query) (dfirst query precondition) current displayed
    change transportRunEvidence _ _ presentationEq outerEvidence = _ at h
    change transportRunEvidence _ _ presentationEq outerEvidence =
      mappedStateEvidence
    exact h
  let PresentationEvidence := fun result :
      P.B query × PFunctor.M (Q ⊸ y.{uA', uB}) =>
    S.direction query precondition result.1 ×
      Display.M (Display.responder T) result.2
  have hPresentationSigma :
      (⟨outerResult, outerEvidence⟩ :
        Σ result, PresentationEvidence result) =
      ⟨presentedResult, mappedStateEvidence⟩ := by
    apply Sigma.ext presentationEq
    exact
      (transportRunEvidence_heq _ _ presentationEq outerEvidence).symm.trans
        (heq_of_eq hPresentation)
  have hOuterPost : outerEvidence.1 ≍ leftObligation.1 :=
    congr_arg_heq
      (fun result : Σ result, PresentationEvidence result => result.2.1)
      hPresentationSigma
  have hLeft :
      (respondDisplayed S sequential query precondition).1 = outerEvidence.1 := by
    exact respondDisplayed_reindexDisplayedBehavior_post S T first dfirst
      (reindexBehavior second current) middle query precondition
  have hRight :
      (respondDisplayed S composite query precondition).1 = rightObligation.1 := by
    have h := respondDisplayed_reindexDisplayedBehavior_post S U
      (second.comp first) (dsecond.comp dfirst)
      current displayed query precondition
    change (respondDisplayed S composite query precondition).1 = _ at h
    change _ = rightObligation.1
    exact h
  exact (heq_of_eq hLeft).trans
    (hOuterPost.trans (hPost.trans (heq_of_eq hRight.symm)))

/-- Successive state-free displayed behavior reindexing agrees with reindexing
by the displayed Kleisli composite, after the canonical equality of the
underlying ordinary behaviors. -/
theorem reindexDisplayedBehavior_comp
    {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA', uB}}
    {RPoly : PFunctor.{uA'', uB'}}
    (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{uA', uB, uC', uD'} Q)
    (U : Display.{uA'', uB', uC'', uD''} RPoly)
    (second : Handler (FreeM RPoly) Q)
    (dsecond : Display.Handler T U second)
    (first : Handler (FreeM Q) P)
    (dfirst : Display.Handler S T first)
    (behavior : PFunctor.M (RPoly ⊸ y.{uA'', uB'}))
    (displayedBehavior : Display.M (Display.responder U) behavior) :
    Display.M.transport (reindexBehavior_comp second first behavior)
        (reindexDisplayedBehavior S T first dfirst
          (reindexBehavior second behavior)
          (reindexDisplayedBehavior T U second dsecond
            behavior displayedBehavior)) =
      reindexDisplayedBehavior S U (second.comp first)
        (dsecond.comp dfirst) behavior displayedBehavior := by
  refine respondDisplayed_bisim S (fun _ left right => ∃ current displayed,
      left.toM = (reindexDisplayedBehavior S T first dfirst (reindexBehavior second current)
        (reindexDisplayedBehavior T U second dsecond current displayed)).toM ∧
      right.toM = (reindexDisplayedBehavior S U (second.comp first) (dsecond.comp dfirst)
        current displayed).toM)
    ?_ ⟨behavior, displayedBehavior, Display.M.toM_transport _ _, rfl⟩
  rintro _ left right ⟨current, displayed, hLeft, hRight⟩ query precondition
  -- Displayed behaviors with the same erased tree respond in the same way.
  have respond_congr {tree tree'} {d : Display.M (Display.responder S) tree}
      {d' : Display.M (Display.responder S) tree'} (h : d.toM = d'.toM) :
      (respondDisplayed S d query precondition).1 ≍
          (respondDisplayed S d' query precondition).1 ∧
        (respondDisplayed S d query precondition).2.toM =
          (respondDisplayed S d' query precondition).2.toM := by
    obtain rfl : tree = tree' := d.root_eq.symm.trans ((congrArg _ h).trans d'.root_eq)
    obtain rfl := IPFunctor.IM.ext _ _ h
    exact ⟨.rfl, rfl⟩
  -- Transported evidence has the same postcondition and reindexes to the same erased tree.
  have outer_congr {x y : P.B query × PFunctor.M (Q ⊸ y.{uA', uB})} (h : x = y)
      {e : S.direction query precondition x.1 × Display.M (Display.responder T) x.2}
      {e' : S.direction query precondition y.1 × Display.M (Display.responder T) y.2}
      (he : transportRunEvidence (S.direction query precondition)
        (Display.M (Display.responder T)) h e = e') :
      e.1 ≍ e'.1 ∧ (reindexDisplayedBehavior S T first dfirst x.2 e.2).toM =
        (reindexDisplayedBehavior S T first dfirst y.2 e'.2).toM := by
    subst h he
    exact ⟨.rfl, rfl⟩
  have nested_congr {x y : P.B query × PFunctor.M (RPoly ⊸ y.{uA'', uB'})} (h : x = y)
      {e : S.direction query precondition x.1 × Display.M (Display.responder U) x.2}
      {e' : S.direction query precondition y.1 × Display.M (Display.responder U) y.2}
      (he : transportRunEvidence (S.direction query precondition)
        (Display.M (Display.responder U)) h e = e') :
      e.1 ≍ e'.1 ∧
        (reindexDisplayedBehavior S T first dfirst (reindexBehavior second x.2)
          (reindexDisplayedBehavior T U second dsecond x.2 e.2)).toM =
        (reindexDisplayedBehavior S T first dfirst (reindexBehavior second y.2)
          (reindexDisplayedBehavior T U second dsecond y.2 e'.2)).toM := by
    subst h he
    exact ⟨.rfl, rfl⟩
  let terminalR := Responder.terminal (P := RPoly)
  let terminalD := Display.Coalgebra.terminal (Display.responder U)
  have hOuter := outer_congr _ (runFreeDisplayed_toDisplayedBehavior T
    (Responder.reindex second terminalR) _
    (Responder.reindexCoalgebra T U second dsecond terminalR terminalD)
    (first query) (dfirst query precondition) current displayed)
  have hNested := nested_congr _ (reindexCoalgebra_comp_obligation S T U first dfirst
    second dsecond terminalR terminalD current displayed query precondition)
  have ⟨hLeftPost, hLeftNext⟩ := respond_congr hLeft
  have ⟨hRightPost, hRightNext⟩ := respond_congr hRight
  exact ⟨eq_of_heq (hLeftPost.trans (hOuter.1.trans (hNested.1.trans hRightPost.symm))), _, _,
    hLeftNext.trans (hOuter.2.trans hNested.2), hRightNext⟩

end Responder
end PFunctor
