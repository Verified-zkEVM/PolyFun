/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Dynamical.Responder.Behavior

/-!
# Witness-preserving responder presentations

A displayed responder presentation is a responder `R` with a witness family `I` over its states
and a coalgebra `Display.Coalgebra (Display.responder S) R.out I`. The coalgebra supplies, for
every responder state and current witness in `I`, the displayed response and the witness for
the next state that `S` requires for each query and precondition witness.
`toDisplayedBehavior`, from `PolyFun/PFunctor/Dynamical/Responder/Behavior.lean`, unfolds that
local data by corecursion into an element of `Display.M (Display.responder S) (R.behavior state)`.

A `PresentationHom` maps one such presentation to another. It maps states and witnesses and
commutes with the totalized one-step semantics, which packages the behavior, the displayed
response, the next state and the next witness. This file gives identity, composition, the map
to the terminal state-free semantics, and reindexing along displayed free handlers. The
specializations to lenses are in `PolyFun/PFunctor/Dynamical/Responder/Lens.lean`.

## Main definitions

* `PFunctor.Responder.PresentationHom`: a homomorphism of displayed responder presentations.
* `PFunctor.Responder.PresentationHom.id`, `PFunctor.Responder.PresentationHom.comp`: identity
  and composition.
* `PFunctor.Responder.PresentationHom.toTerminal`: the homomorphism from a presentation to the
  terminal responder, sending each state to its behavior and each witness to its displayed
  behavior.
* `PFunctor.Responder.reindexPresentationHom`: the homomorphism from a reindexed displayed
  responder to the reindexed terminal responder, sending states and witnesses to their
  behaviors before reindexing.

## Main statements

* `PFunctor.Responder.PresentationHom.toDisplayedBehavior_naturality`: a presentation
  homomorphism preserves displayed behaviors, after transport along the equality of the
  underlying behaviors.
* `PFunctor.Responder.reindexDisplayedBehavior_toDisplayedBehavior`: reindexing a displayed
  state-free behavior agrees with reindexing the displayed responder that presents it, after
  transport along equality of the underlying behaviors.

## Implementation notes

Neither `S` nor `I` is restricted to propositions. Applications may read them as preconditions,
postconditions and invariants, in which case these objects witness a verification result. They
may instead carry traces, resources, logical relations or other `Type`-valued annotations. The
names therefore say **displayed** or **witness-preserving**, not **verified**.
-/

@[expose] public section

universe uA₁ uA₂ uA₃ uB uB' uC₁ uD₁ uC₂ uD₂ uC₃ uD₃ uC₄ uD₄ uC₅ uD₅

namespace PFunctor
namespace Responder

variable {P : PFunctor.{uA₁, uB}} {Q : PFunctor.{uA₂, uB'}}


/-- One witness-preserving responder step on the total state-and-witness
presentation. The result packages the ordinary behavior, current displayed
postcondition data, next responder state, and preserved next-state witness. -/
def displayedTotalStep
    {RPoly : PFunctor.{uA₃, uB}}
    (S : Display.{uA₃, uB, uC₃, uD₃} RPoly)
    {State : Type uC₂} (R : Responder State RPoly)
    (I : State → Type uD₂)
    (displayedR : Display.Coalgebra (Display.responder S) R.out I) :
    (Σ state, I state) →
      (Display.mStep (Display.responder S)).sigmaPFunctor.Obj
        (Σ state, I state)
  | ⟨state, witness⟩ =>
      let obligation := (Display.responderCoalgebraEquiv S R I)
        displayedR state witness
      ⟨⟨R.behavior state, fun query precondition =>
          (obligation query precondition).1⟩,
        fun direction => match direction with
          | ⟨⟨query, trivialDirection⟩, precondition⟩ => by
              cases trivialDirection
              exact ⟨R.next state query,
                (obligation query precondition).2⟩⟩

/-- Extensionality for a totalized displayed responder step. Separating the
ordinary behavior, displayed postcondition, and continuation components keeps
dependent `Sigma`/`HEq` plumbing out of presentation and coherence proofs. -/
theorem displayedTotalStepObj_ext
    {RPoly : PFunctor.{uA₃, uB}}
    (S : Display.{uA₃, uB, uC₃, uD₃} RPoly)
    {α : Type uC₄}
    (left right :
      (Display.mStep (Display.responder S)).sigmaPFunctor.Obj α)
    (hBehavior : left.1.1 = right.1.1)
    (hPostcondition : HEq left.1.2 right.1.2)
    (hContinuation : HEq left.2 right.2) :
    left = right :=
  Sigma.ext (Sigma.ext hBehavior hPostcondition) hContinuation

/-- Sigma-erasing a displayed behavior is the ordinary behavior of its total
state-and-witness presentation. -/
theorem toM_toDisplayedBehavior_eq_corec
    {RPoly : PFunctor.{uA₃, uB}}
    (S : Display.{uA₃, uB, uC₃, uD₃} RPoly)
    {State : Type uC₂} (R : Responder State RPoly)
    (I : State → Type uD₂)
    (displayedR : Display.Coalgebra (Display.responder S) R.out I)
    (state : State) (witness : I state) :
    (toDisplayedBehavior S R I displayedR state witness).toM =
      PFunctor.M.corec (displayedTotalStep S R I displayedR) ⟨state, witness⟩ :=
  congrFun (PFunctor.M.corec_unique _
    (fun current : Σ state, I state =>
      (toDisplayedBehavior S R I displayedR current.1 current.2).toM)
    fun _ => rfl) ⟨state, witness⟩

/-- A homomorphism between witness-preserving responder presentations. The state
and witness maps remain split so the latter visibly respects its dependent
state index; an arbitrary homomorphism of total sigma coalgebras would erase
that useful presentation structure. The sole law says that mapping a source
state and witness commutes with the complete totalized
witness-preserving step. Because answers, postconditions, next states, and next
witnesses are packaged together, the law requires neither `HEq` nor exposed
casts. -/
structure PresentationHom
    {RPoly : PFunctor.{uA₃, uB}}
    (S : Display.{uA₃, uB, uC₃, uD₃} RPoly)
    {SourceState : Type uC₁} (source : Responder SourceState RPoly)
    (SourceWitness : SourceState → Type uD₁)
    (displayedSource : Display.Coalgebra (Display.responder S)
      source.out SourceWitness)
    {TargetState : Type uC₂} (target : Responder TargetState RPoly)
    (TargetWitness : TargetState → Type uD₂)
    (displayedTarget : Display.Coalgebra (Display.responder S)
      target.out TargetWitness) where
  /-- Map the underlying responder state. -/
  toState : SourceState → TargetState
  /-- Map its dependent witness into the fiber over the mapped state. -/
  toWitness : (state : SourceState) →
    SourceWitness state → TargetWitness (toState state)
  map_step : ∀ state witness,
    displayedTotalStep S target TargetWitness displayedTarget
        ⟨toState state, toWitness state witness⟩ =
      (Display.mStep (Display.responder S)).sigmaPFunctor.map
        (fun stateAndWitness =>
          ⟨toState stateAndWitness.1,
            toWitness stateAndWitness.1 stateAndWitness.2⟩)
        (displayedTotalStep S source SourceWitness displayedSource
          ⟨state, witness⟩)

namespace PresentationHom

variable
    {RPoly : PFunctor.{uA₃, uB}}
    {S : Display.{uA₃, uB, uC₃, uD₃} RPoly}
    {SourceState : Type uC₁} {source : Responder SourceState RPoly}
    {SourceWitness : SourceState → Type uD₁}
    {displayedSource : Display.Coalgebra (Display.responder S)
      source.out SourceWitness}
    {TargetState : Type uC₂} {target : Responder TargetState RPoly}
    {TargetWitness : TargetState → Type uD₂}
    {displayedTarget : Display.Coalgebra (Display.responder S)
      target.out TargetWitness}

/-- The induced map on total state-and-witness sigma types. -/
def totalMap
    (f : PresentationHom S source SourceWitness displayedSource
      target TargetWitness displayedTarget) :
    (Σ state, SourceWitness state) →
      (Σ state, TargetWitness state)
  | ⟨state, witness⟩ => ⟨f.toState state, f.toWitness state witness⟩

/-- Transport a dependent witness map along equality of its state map. -/
def transportToWitness
    {State₁ : Type uC₁} {Witness₁ : State₁ → Type uD₁}
    {State₂ : Type uC₂} {Witness₂ : State₂ → Type uD₂}
    {toState₁ toState₂ : State₁ → State₂}
    (h : toState₁ = toState₂) :
    ((state : State₁) → Witness₁ state → Witness₂ (toState₁ state)) →
      ((state : State₁) → Witness₁ state → Witness₂ (toState₂ state)) :=
  h ▸ _root_.id

/-- Presentation homomorphisms are determined by their state and dependent
witness maps; preservation proofs are propositionally irrelevant. -/
@[ext (iff := false)] theorem ext
    (f g : PresentationHom S source SourceWitness displayedSource
      target TargetWitness displayedTarget)
    (hState : f.toState = g.toState)
    (hWitness : transportToWitness hState f.toWitness = g.toWitness) :
    f = g := by
  cases f
  cases g
  cases hState
  cases hWitness
  rfl

/-- Identity homomorphism of a displayed responder presentation. -/
def id : PresentationHom S source SourceWitness displayedSource
    source SourceWitness displayedSource where
  toState := _root_.id
  toWitness := fun _ => _root_.id
  map_step _ _ := rfl

/-- Composition of displayed presentation homomorphisms. -/
def comp
    {MiddleState : Type uC₂} {middle : Responder MiddleState RPoly}
    {MiddleWitness : MiddleState → Type uD₂}
    {displayedMiddle : Display.Coalgebra (Display.responder S)
      middle.out MiddleWitness}
    {FinalState : Type uC₄} {final : Responder FinalState RPoly}
    {FinalWitness : FinalState → Type uD₄}
    {displayedFinal : Display.Coalgebra (Display.responder S)
      final.out FinalWitness}
    (second : PresentationHom S middle MiddleWitness
      displayedMiddle final FinalWitness displayedFinal)
    (first : PresentationHom S source SourceWitness displayedSource
      middle MiddleWitness displayedMiddle) :
    PresentationHom S source SourceWitness displayedSource
      final FinalWitness displayedFinal where
  toState state := second.toState (first.toState state)
  toWitness state witness :=
    second.toWitness (first.toState state) (first.toWitness state witness)
  map_step state witness := by
    rw [second.map_step, first.map_step]
    rfl

@[simp] theorem id_toState (state : SourceState) :
    (id : PresentationHom S source SourceWitness displayedSource
      source SourceWitness displayedSource).toState state = state :=
  rfl

@[simp] theorem id_toWitness (state : SourceState)
    (witness : SourceWitness state) :
    (id : PresentationHom S source SourceWitness displayedSource
      source SourceWitness displayedSource).toWitness state witness = witness :=
  rfl

@[simp] theorem comp_toState
    {MiddleState : Type uC₂} {middle : Responder MiddleState RPoly}
    {MiddleWitness : MiddleState → Type uD₂}
    {displayedMiddle : Display.Coalgebra (Display.responder S)
      middle.out MiddleWitness}
    {FinalState : Type uC₄} {final : Responder FinalState RPoly}
    {FinalWitness : FinalState → Type uD₄}
    {displayedFinal : Display.Coalgebra (Display.responder S)
      final.out FinalWitness}
    (second : PresentationHom S middle MiddleWitness
      displayedMiddle final FinalWitness displayedFinal)
    (first : PresentationHom S source SourceWitness displayedSource
      middle MiddleWitness displayedMiddle) (state : SourceState) :
    (second.comp first).toState state =
      second.toState (first.toState state) :=
  rfl

@[simp] theorem comp_toWitness
    {MiddleState : Type uC₂} {middle : Responder MiddleState RPoly}
    {MiddleWitness : MiddleState → Type uD₂}
    {displayedMiddle : Display.Coalgebra (Display.responder S)
      middle.out MiddleWitness}
    {FinalState : Type uC₄} {final : Responder FinalState RPoly}
    {FinalWitness : FinalState → Type uD₄}
    {displayedFinal : Display.Coalgebra (Display.responder S)
      final.out FinalWitness}
    (second : PresentationHom S middle MiddleWitness
      displayedMiddle final FinalWitness displayedFinal)
    (first : PresentationHom S source SourceWitness displayedSource
      middle MiddleWitness displayedMiddle)
    (state : SourceState) (witness : SourceWitness state) :
    (second.comp first).toWitness state witness =
      second.toWitness (first.toState state)
        (first.toWitness state witness) :=
  rfl

@[simp] theorem id_comp
    (f : PresentationHom S source SourceWitness displayedSource
      target TargetWitness displayedTarget) :
    id.comp f = f :=
  rfl

@[simp] theorem comp_id
    (f : PresentationHom S source SourceWitness displayedSource
      target TargetWitness displayedTarget) :
    f.comp id = f :=
  rfl

theorem comp_assoc
    {MiddleState : Type uC₂} {middle : Responder MiddleState RPoly}
    {MiddleWitness : MiddleState → Type uD₂}
    {displayedMiddle : Display.Coalgebra (Display.responder S)
      middle.out MiddleWitness}
    {NextState : Type uC₄} {next : Responder NextState RPoly}
    {NextWitness : NextState → Type uD₄}
    {displayedNext : Display.Coalgebra (Display.responder S)
      next.out NextWitness}
    {FinalState : Type uC₅} {final : Responder FinalState RPoly}
    {FinalWitness : FinalState → Type uD₅}
    {displayedFinal : Display.Coalgebra (Display.responder S)
      final.out FinalWitness}
    (third : PresentationHom S next NextWitness displayedNext
      final FinalWitness displayedFinal)
    (second : PresentationHom S middle MiddleWitness
      displayedMiddle next NextWitness displayedNext)
    (first : PresentationHom S source SourceWitness displayedSource
      middle MiddleWitness displayedMiddle) :
    (third.comp second).comp first = third.comp (second.comp first) :=
  rfl

/-- Map any displayed responder presentation to its terminal state-free
semantics. This is the reusable boundary between state-presented and
state-free displayed behavior. -/
def toTerminal
    (S : Display.{uA₁, uB, uC₁, uD₁} P)
    {State : Type uC₂} (R : Responder State P)
    (I : State → Type uD₂)
    (displayedR : Display.Coalgebra (Display.responder S) R.out I) :
    PresentationHom S R I displayedR
      (Responder.terminal (P := P))
      (Display.M (Display.responder S))
      (Display.Coalgebra.terminal (Display.responder S)) where
  toState state := R.behavior state
  toWitness state witness :=
    toDisplayedBehavior S R I displayedR state witness
  map_step _ _ := displayedTotalStepObj_ext S _ _ (terminal_behavior _) .rfl .rfl

/-- The base behavior equality carried by a displayed presentation
homomorphism. -/
theorem behavior_eq
    (f : PresentationHom S source SourceWitness displayedSource
      target TargetWitness displayedTarget)
    (state : SourceState) (witness : SourceWitness state) :
    target.behavior (f.toState state) = source.behavior state :=
  congrArg (fun node => node.1.1) (f.map_step state witness)

/-- Displayed terminal semantics is natural under a displayed presentation
homomorphism. -/
theorem toDisplayedBehavior_naturality
    (f : PresentationHom S source SourceWitness displayedSource
      target TargetWitness displayedTarget)
    (state : SourceState) (witness : SourceWitness state) :
    Display.M.transport (f.behavior_eq state witness)
        (toDisplayedBehavior S target TargetWitness displayedTarget
          (f.toState state) (f.toWitness state witness)) =
      toDisplayedBehavior S source SourceWitness displayedSource
        state witness := by
  apply IPFunctor.IM.ext
  rw [Display.M.toM_transport, toM_toDisplayedBehavior_eq_corec, toM_toDisplayedBehavior_eq_corec]
  refine congrFun (PFunctor.M.corec_unique _ (fun current =>
    PFunctor.M.corec (displayedTotalStep S target TargetWitness displayedTarget)
      (f.totalMap current)) fun current => ?_) ⟨state, witness⟩
  rw [PFunctor.M.dest_corec, totalMap, f.map_step]
  rfl

end PresentationHom

/-- Presenting a reindexed displayed responder through terminal state-free
semantics is a displayed presentation homomorphism. -/
def reindexPresentationHom
    {S : Display.{uA₁, uB, uC₁, uD₁} P}
    {T : Display.{uA₂, uB', uC₂, uD₂} Q}
    (f : PFunctor.Handler (PFunctor.FreeM Q) P)
    (df : Display.Handler S T f)
    {State : Type uC₃} (R : Responder State Q)
    (I : State → Type uD₃)
    (displayedR : Display.Coalgebra (Display.responder T) R.out I) :
    PresentationHom S
      (Responder.reindex f R) I
      (Responder.reindexCoalgebra S T f df R displayedR)
      (Responder.reindex f (Responder.terminal (P := Q)))
      (Display.M (Display.responder T))
      (Responder.reindexCoalgebra S T f df
        (Responder.terminal (P := Q))
        (Display.Coalgebra.terminal (Display.responder T))) where
  toState state := R.behavior state
  toWitness state witness := toDisplayedBehavior T R I displayedR state witness
  map_step state witness := by
    -- The two runs of `f query` return equal results, with matching displayed evidence.
    have hRun query precondition :
        (⟨_, _⟩ : Σ result : P.B query × PFunctor.M (Q ⊸ y.{uA₂, uB'}),
          S.direction query precondition result.1 × Display.M (Display.responder T) result.2) =
        ⟨_, _⟩ :=
      Sigma.ext (runFree_terminal R (f query) state)
        ((transportRunEvidence_heq _ _ _ _).symm.trans (heq_of_eq
          (runFreeDisplayed_toDisplayedBehavior T R I displayedR (f query)
            (df query precondition) state witness)))
    refine displayedTotalStepObj_ext S _ _ (reindexBehavior_behavior f R state) ?_
      (heq_of_eq (funext fun ⟨⟨query, _⟩, precondition⟩ => ?_))
    · refine Function.hfunext rfl fun query _ hQuery => ?_
      cases hQuery
      refine Function.hfunext rfl fun precondition _ hPrecondition => ?_
      cases hPrecondition
      exact congr_arg_heq (fun result => result.2.1) (hRun query precondition)
    · exact congrArg (fun result => (⟨result.1.2, result.2.2⟩ :
        Σ behavior, Display.M (Display.responder T) behavior)) (hRun query precondition)

/-- State-free displayed reindexing agrees with reindexing the presenting
displayed responder, after the ordinary presentation equality. -/
theorem reindexDisplayedBehavior_toDisplayedBehavior
    {S : Display.{uA₁, uB, uC₁, uD₁} P}
    {T : Display.{uA₂, uB', uC₂, uD₂} Q}
    (f : PFunctor.Handler (PFunctor.FreeM Q) P)
    (df : Display.Handler S T f)
    {State : Type uC₃} (R : Responder State Q)
    (I : State → Type uD₃)
    (displayedR : Display.Coalgebra (Display.responder T) R.out I)
    (state : State) (witness : I state) :
    Display.M.transport (reindexBehavior_behavior f R state)
        (reindexDisplayedBehavior S T f df (R.behavior state)
          (toDisplayedBehavior T R I displayedR state witness)) =
      toDisplayedBehavior S (Responder.reindex f R) I
        (Responder.reindexCoalgebra S T f df R displayedR)
        state witness :=
  (reindexPresentationHom f df R I displayedR).toDisplayedBehavior_naturality state witness

end Responder
end PFunctor
