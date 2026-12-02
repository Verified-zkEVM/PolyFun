/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

-- import all: unfolds `Process.step`
import all PolyFun.Interaction.Concurrent.Process
-- import all: unfolds `controllerPath`, `currentController`
import all PolyFun.Interaction.Concurrent.Run
public import PolyFun.Interaction.Concurrent.Run

/-!
# Observation equivalence for concurrent processes

This file describes what a party can tell apart from executions of a closed-world process
`Interaction.Concurrent.Process`. The process semantics gives each local observation its own
dependent type, which suits reasoning inside one execution. To compare different executions,
processes or refinement layers, the file packs each observation together with its type
(`Interaction.Concurrent.Observation.PackedObs`) and compares lists of packed observations.

A step relation says when one step of one process matches one step of another. It lifts to finite
prefixes and to runs: two runs match when their first `n` steps match for every `n`. The step
relations `byController`, `byPath`, `byEvent`, `byTicket` and `byObservation` compare one piece
of step data. For each of them, matching runs have equal sequences of that data. With
`byObservation me`, matching runs are the runs that party `me` cannot tell apart, step by step.

## Main definitions

* `Interaction.Concurrent.Observation.PackedObs`: an observed value packed with its type.
* `Interaction.Concurrent.Observation.Step.obsList`: the packed observations of one party along
  one step path.
* `Interaction.Concurrent.Observation.Process.Run.observationsUpTo`: the packed observations of
  one party along the first `n` steps of a run.
* `Interaction.Concurrent.Observation.Process.Prefix.Rel`,
  `Interaction.Concurrent.Observation.Process.Run.Rel`: two prefixes, or two runs, match step by
  step under a step relation.
* `Interaction.Concurrent.Observation.Process.StepRel.byObservation`: two steps match when one
  party makes the same packed observations in both.

## Main statements

* `Interaction.Concurrent.Observation.Process.Run.rel_of_pointwise`: runs whose steps match
  pointwise match as runs.
* `Interaction.Concurrent.Observation.Process.Run.observationsUpTo_eq_of_relUpTo_byObservation`:
  if two runs match by observation for `me` for their first `n` steps, those prefixes give
  `me` the same packed observations.
-/

public section

universe u v w

namespace Interaction
namespace Concurrent
namespace Observation

/--
`PackedObs` is a locally observed value packaged together with its observation
type.

This is the simplest uniform carrier for local observations whose precise type
may vary from one visited node to the next.
-/
structure PackedObs : Type (w + 1) where
  /-- The type of the locally observed value. -/
  α : Type w
  /-- The locally observed value itself. -/
  val : α

namespace Step
namespace Observed

/--
Forget the dependent indices of an observed sequential path and keep only
the concrete packed sequence of observations that was exposed locally.

This is the uniform, comparison-friendly summary of what one party learned from
one complete sequential step path.
-/
def toList {Party : Type u} [DecidableEq Party] {me : Party} :
    {spec : Interaction.TypeTree.{w}} →
      {semantics : PFunctor.FreeM.Displayed.Decoration (StepContext Party) spec} →
      {tr : PFunctor.FreeM.Path spec} →
      Interaction.Concurrent.Step.Observed me semantics tr →
      List PackedObs
  | .done, _, _, .done => []
  | .node _ _, _, _, .step obs rest =>
      ⟨_, obs⟩ :: toList rest

end Observed

/--
`obsList me step tr` is the packed sequence of local observations available to
the fixed party `me` while the sequential process step `step` executes along
the path `tr`.

This forgets the exact dependent observation types but keeps their concrete
values in order, which makes it the basic comparison object for one process
step.
-/
def obsList {Party : Type u} [DecidableEq Party] (me : Party)
    {P : Type v} (step : Interaction.Concurrent.Step Party P)
    (tr : PFunctor.FreeM.Path step.tree) : List PackedObs :=
  Observed.toList (Interaction.Concurrent.Step.observe me step tr)

end Step

namespace Process
namespace Trace

/--
The per-step packed local observations exposed along a finite complete process
trace.

Each list element corresponds to one executed process step and stores the local
observations that `me` obtained during that step.
-/
def observations {Party : Type u} [DecidableEq Party]
    {P : Type v} {process : Process P Party} (me : Party) :
    {p : process.Proc} → Process.Trace process p → List (List PackedObs)
  | _, .done _ => []
  | p, .step tr tail =>
      Step.obsList me (process.step p) tr :: observations me tail

end Trace

namespace Prefix

/--
The per-step packed local observations exposed along a finite process prefix.

This is the prefix-level analogue of `Trace.observations`.
-/
def observations {Party : Type u} [DecidableEq Party]
    {P : Type v} {process : Process P Party} (me : Party) :
    {p : process.Proc} → {n : Nat} → Process.Prefix process p n →
      List (List PackedObs)
  | _, _, .nil => []
  | p, _, .step tr tail =>
      Step.obsList me (process.step p) tr :: observations me tail

/--
`Rel rel left right` states that the two finite prefixes `left` and `right`
match step-by-step according to the path relation `rel`.

The length index forces the two prefixes to have the same number of executed
steps.

So `Prefix.Rel` is the generic finite-horizon comparison interface: the caller
chooses what it means for one process step of `left` to match one process step
of `right`, and `Rel` lifts that choice to whole finite prefixes.
-/
def Rel {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    (rel : Concurrent.Process.StepRel left right) :
    {pL : left.Proc} → {pR : right.Proc} → {n : Nat} →
      Process.Prefix left pL n → Process.Prefix right pR n → Prop
  | _, _, _, .nil, .nil => True
  | pL, pR, _, .step trL tailL, .step trR tailR =>
      rel ⟨pL, trL⟩ ⟨pR, trR⟩ ∧ Rel rel tailL tailR

/-- Transporting both prefixes along equal start states does not change their
matching relation. -/
theorem rel_cast {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    (rel : Concurrent.Process.StepRel left right)
    {pL pL' : left.Proc} {pR pR' : right.Proc} {n : Nat}
    (hL : pL = pL') (hR : pR = pR')
    (leftPrefix : Process.Prefix left pL n)
    (rightPrefix : Process.Prefix right pR n) :
    Rel rel (hL ▸ leftPrefix) (hR ▸ rightPrefix) ↔
      Rel rel leftPrefix rightPrefix := by
  grind

end Prefix

/--
`StepRel left right` is `Concurrent.Process.StepRel left right`: a relation
between concrete steps of two processes. Each step pairs its source process
state with the complete path selected there.

Refinement, equivalence and the observation-preservation lemmas below match
steps through such a relation. The permissive relation and conjunction are the
lattice operations `⊤` and `⊓` on relations.
-/
abbrev StepRel {Party : Type u}
    {P₁ P₂ : Type v} (left : Process P₁ Party) (right : Process P₂ Party) :=
  Concurrent.Process.StepRel left right

namespace StepRel

/--
Match two paths by equality of their current controlling parties.
-/
def byController {Party : Type u} {P₁ P₂ : Type v} {left : Process P₁ Party}
    {right : Process P₂ Party} : StepRel left right :=
  fun ⟨pL, trL⟩ ⟨pR, trR⟩ =>
    (left.step pL).currentController? trL = (right.step pR).currentController? trR

/--
Match two paths by equality of their full controller paths.
-/
def byPath {Party : Type u} {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party} :
    StepRel left right :=
  fun ⟨pL, trL⟩ ⟨pR, trR⟩ =>
    (left.step pL).controllerPath trL = (right.step pR).controllerPath trR

/--
Match two paths by equality of stable external event labels.
-/
def byEvent {Party : Type u} {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    {Event : Type w} (eventL : left.EventMap Event) (eventR : right.EventMap Event) :
    StepRel left right :=
  fun ⟨pL, trL⟩ ⟨pR, trR⟩ =>
    eventL pL trL = eventR pR trR

/--
Match two paths by equality of stable tickets.
-/
@[expose]
def byTicket {Party : Type u} {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    {Ticket : Type w} (ticketL : left.TicketMap Ticket) (ticketR : right.TicketMap Ticket) :
    StepRel left right :=
  fun ⟨pL, trL⟩ ⟨pR, trR⟩ =>
    ticketL pL trL = ticketR pR trR

/-- Match two paths by equality of the packed local observations exposed
to one fixed party.

This is the relation that identifies executions that are observationally
indistinguishable to `me` at the step level.
-/
@[expose]
def byObservation {Party : Type u} [DecidableEq Party]
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party} (me : Party) :
    StepRel left right :=
  fun ⟨pL, trL⟩ ⟨pR, trR⟩ =>
    let obsL : List PackedObs := Step.obsList me (left.step pL) trL
    let obsR : List PackedObs := Step.obsList me (right.step pR) trR
    obsL = obsR

end StepRel

namespace Prefix

/-- Matching by current controller equality preserves the extracted controller
sequence of finite prefixes. -/
theorem currentControllers_eq_of_relByController {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    {pL : left.Proc} {pR : right.Proc} {n : Nat}
    {leftPrefix : Process.Prefix left pL n}
    {rightPrefix : Process.Prefix right pR n}
    (hrel : Rel StepRel.byController leftPrefix rightPrefix) :
    Process.Prefix.currentControllers leftPrefix =
      Process.Prefix.currentControllers rightPrefix := by
  revert pR rightPrefix
  induction leftPrefix with
  | nil =>
      intro pR rightPrefix
      cases rightPrefix
      intro _
      rfl
  | step trL tailL ih =>
      intro pR rightPrefix
      cases rightPrefix with
      | step trR tailR =>
          intro hrel
          rcases hrel with ⟨hHead, hTail⟩
          have hTail' : Rel StepRel.byController tailL tailR := by
            simpa using hTail
          have hHead' :
              (left.step _).currentController? trL = (right.step _).currentController? trR := by
            simpa [StepRel.byController] using hHead
          change (left.step _).currentController? trL ::
              Process.Prefix.currentControllers tailL =
            (right.step _).currentController? trR ::
              Process.Prefix.currentControllers tailR
          simp [hHead', ih hTail']

/-- Matching by controller-path equality preserves the extracted controller
path sequence of finite prefixes. -/
theorem controllerPaths_eq_of_relByPath {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    {pL : left.Proc} {pR : right.Proc} {n : Nat}
    {leftPrefix : Process.Prefix left pL n}
    {rightPrefix : Process.Prefix right pR n}
    (hrel : Rel StepRel.byPath leftPrefix rightPrefix) :
    Process.Prefix.controllerPaths leftPrefix =
      Process.Prefix.controllerPaths rightPrefix := by
  revert pR rightPrefix
  induction leftPrefix with
  | nil =>
      intro pR rightPrefix
      cases rightPrefix
      intro _
      rfl
  | step trL tailL ih =>
      intro pR rightPrefix
      cases rightPrefix with
      | step trR tailR =>
          intro hrel
          rcases hrel with ⟨hHead, hTail⟩
          have hTail' : Rel StepRel.byPath tailL tailR := by
            simpa using hTail
          have hHead' :
              (left.step _).controllerPath trL = (right.step _).controllerPath trR := by
            simpa [StepRel.byPath] using hHead
          change (left.step _).controllerPath trL ::
              Process.Prefix.controllerPaths tailL =
            (right.step _).controllerPath trR ::
              Process.Prefix.controllerPaths tailR
          simp [hHead', ih hTail']

/-- Matching by stable event equality preserves the extracted event sequence of
finite prefixes. -/
theorem events_eq_of_relByEvent {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party} {Event : Type w}
    (eventL : left.EventMap Event) (eventR : right.EventMap Event)
    {pL : left.Proc} {pR : right.Proc} {n : Nat}
    {leftPrefix : Process.Prefix left pL n}
    {rightPrefix : Process.Prefix right pR n}
    (hrel : Rel (StepRel.byEvent eventL eventR) leftPrefix rightPrefix) :
    Process.Prefix.events eventL leftPrefix =
      Process.Prefix.events eventR rightPrefix := by
  revert pR rightPrefix
  induction leftPrefix with
  | nil =>
      intro pR rightPrefix
      cases rightPrefix
      intro _
      rfl
  | step trL tailL ih =>
      intro pR rightPrefix
      cases rightPrefix with
      | step trR tailR =>
          intro hrel
          rcases hrel with ⟨hHead, hTail⟩
          have hTail' : Rel (StepRel.byEvent eventL eventR) tailL tailR := by
            simpa using hTail
          have hHead' : eventL _ trL = eventR _ trR := by
            simpa [StepRel.byEvent] using hHead
          change eventL _ trL :: Process.Prefix.events eventL tailL =
            eventR _ trR :: Process.Prefix.events eventR tailR
          simp [hHead', ih hTail']

/-- Matching by stable ticket equality preserves the extracted ticket sequence
of finite prefixes. -/
theorem tickets_eq_of_relByTicket {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party} {Ticket : Type w}
    (ticketL : left.TicketMap Ticket) (ticketR : right.TicketMap Ticket)
    {pL : left.Proc} {pR : right.Proc} {n : Nat}
    {leftPrefix : Process.Prefix left pL n}
    {rightPrefix : Process.Prefix right pR n}
    (hrel : Rel (StepRel.byTicket ticketL ticketR) leftPrefix rightPrefix) :
    Process.Prefix.tickets ticketL leftPrefix =
      Process.Prefix.tickets ticketR rightPrefix := by
  revert pR rightPrefix
  induction leftPrefix with
  | nil =>
      intro pR rightPrefix
      cases rightPrefix
      intro _
      rfl
  | step trL tailL ih =>
      intro pR rightPrefix
      cases rightPrefix with
      | step trR tailR =>
          intro hrel
          rcases hrel with ⟨hHead, hTail⟩
          have hTail' : Rel (StepRel.byTicket ticketL ticketR) tailL tailR := by
            simpa using hTail
          have hHead' : ticketL _ trL = ticketR _ trR := by
            simpa [StepRel.byTicket] using hHead
          change ticketL _ trL :: Process.Prefix.tickets ticketL tailL =
            ticketR _ trR :: Process.Prefix.tickets ticketR tailR
          simp [hHead', ih hTail']

/-- Matching by local observation equality preserves the packed observation
sequence of finite prefixes for the chosen party. -/
theorem observations_eq_of_relByObservation {Party : Type u} [DecidableEq Party]
    (me : Party)
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    {pL : left.Proc} {pR : right.Proc} {n : Nat}
    {leftPrefix : Process.Prefix left pL n}
    {rightPrefix : Process.Prefix right pR n}
    (hrel : Rel (StepRel.byObservation me) leftPrefix rightPrefix) :
    observations me leftPrefix = observations me rightPrefix := by
  revert pR rightPrefix
  induction leftPrefix with
  | nil =>
      intro pR rightPrefix
      cases rightPrefix
      intro _
      rfl
  | step trL tailL ih =>
      intro pR rightPrefix
      cases rightPrefix with
      | step trR tailR =>
          intro hrel
          rcases hrel with ⟨hHead, hTail⟩
          have hTail' : Rel (StepRel.byObservation me) tailL tailR := by
            simpa using hTail
          have hHead' :
              Step.obsList me (left.step _) trL = Step.obsList me (right.step _) trR := by
            simpa [StepRel.byObservation] using hHead
          change Step.obsList me (left.step _) trL :: observations me tailL =
            Step.obsList me (right.step _) trR :: observations me tailR
          simp [hHead', ih hTail']

end Prefix

namespace Run

/--
The per-step packed local observations exposed along the first `n` steps of the
run `run`.

This is the infinite-run analogue of `Prefix.observations`, truncated to the
first `n` steps.
-/
def observationsUpTo {Party : Type u} [DecidableEq Party]
    {P : Type v} {process : Process P Party} (me : Party)
    (run : Process.Run process) : Nat → List (List PackedObs)
  | 0 => []
  | n + 1 =>
      Step.obsList me (process.step (run.state 0)) (run.path 0) ::
        observationsUpTo me run.tail n

/--
`RelUpTo rel left right n` states that the first `n` executed steps of the
runs `left` and `right` match step-by-step according to `rel`.

This is the finite-prefix comparison predicate for runs.
-/
def RelUpTo {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    (rel : StepRel left right)
    (leftRun : Process.Run left) (rightRun : Process.Run right) : Nat → Prop
  | 0 => True
  | n + 1 =>
      rel ⟨leftRun.state 0, leftRun.path 0⟩
          ⟨rightRun.state 0, rightRun.path 0⟩ ∧
        RelUpTo rel leftRun.tail rightRun.tail n

/--
`Rel rel left right` states that every finite prefix of the runs `left` and
`right` matches according to `rel`.

So two runs are related when they remain indistinguishable at every finite
horizon under the chosen step-matching criterion.
-/
def Rel {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    (rel : StepRel left right)
    (leftRun : Process.Run left) (rightRun : Process.Run right) : Prop :=
  ∀ n, RelUpTo rel leftRun rightRun n

/-- Pointwise path matching implies prefix matching of the first `n`
steps. -/
theorem relUpTo_of_pointwise {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    (rel : StepRel left right)
    (leftRun : Process.Run left) (rightRun : Process.Run right)
    (hrel : ∀ n, rel ⟨leftRun.state n, leftRun.path n⟩
      ⟨rightRun.state n, rightRun.path n⟩) :
    ∀ n, RelUpTo rel leftRun rightRun n := by
  intro n
  induction n generalizing leftRun rightRun with
  | zero =>
      trivial
  | succ n ih =>
      exact ⟨hrel 0, ih leftRun.tail rightRun.tail fun k => hrel k.succ⟩

/-- Pointwise path matching implies full run matching. -/
theorem rel_of_pointwise {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    (rel : StepRel left right)
    (leftRun : Process.Run left) (rightRun : Process.Run right)
    (hrel : ∀ n, rel ⟨leftRun.state n, leftRun.path n⟩
      ⟨rightRun.state n, rightRun.path n⟩) :
    Rel rel leftRun rightRun :=
  relUpTo_of_pointwise rel leftRun rightRun hrel

/-- Matching by current controller equality preserves the extracted controller
sequence of the first `n` run steps. -/
theorem currentControllersUpTo_eq_of_relUpTo_byController {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    (leftRun : Process.Run left) (rightRun : Process.Run right) {n : Nat}
    (hrel : RelUpTo StepRel.byController leftRun rightRun n) :
    leftRun.currentControllersUpTo n = rightRun.currentControllersUpTo n := by
  induction n generalizing leftRun rightRun with
  | zero => rfl
  | succ n ih =>
      rcases hrel with ⟨hHead, hTail⟩
      have hHead' : leftRun.currentController? 0 = rightRun.currentController? 0 := by
        simpa [StepRel.byController, Process.Run.currentController?] using hHead
      grind

/-- Matching by controller-path equality preserves the extracted controller-path
sequence of the first `n` run steps. -/
theorem controllerPathsUpTo_eq_of_relUpTo_byPath {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    (leftRun : Process.Run left) (rightRun : Process.Run right) {n : Nat}
    (hrel : RelUpTo StepRel.byPath leftRun rightRun n) :
    leftRun.controllerPathsUpTo n = rightRun.controllerPathsUpTo n := by
  induction n generalizing leftRun rightRun with
  | zero => rfl
  | succ n ih =>
      rcases hrel with ⟨hHead, hTail⟩
      have hHead' : leftRun.controllerPath 0 = rightRun.controllerPath 0 := by
        simpa [StepRel.byPath, Process.Run.controllerPath] using hHead
      grind

/-- Matching by stable event equality preserves the extracted event sequence of
the first `n` run steps. -/
theorem eventsUpTo_eq_of_relUpTo_byEvent {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party} {Event : Type w}
    (eventL : left.EventMap Event) (eventR : right.EventMap Event)
    (leftRun : Process.Run left) (rightRun : Process.Run right) {n : Nat}
    (hrel : RelUpTo (StepRel.byEvent eventL eventR) leftRun rightRun n) :
    leftRun.eventsUpTo eventL n = rightRun.eventsUpTo eventR n := by
  induction n generalizing leftRun rightRun with
  | zero => rfl
  | succ n ih =>
      rcases hrel with ⟨hHead, hTail⟩
      have hHead' : leftRun.event eventL 0 = rightRun.event eventR 0 := by
        simp only [Process.Run.event]; exact hHead
      grind

/-- Matching by stable ticket equality preserves the extracted ticket sequence
of the first `n` run steps. -/
theorem ticketsUpTo_eq_of_relUpTo_byTicket {Party : Type u}
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party} {Ticket : Type w}
    (ticketL : left.TicketMap Ticket) (ticketR : right.TicketMap Ticket)
    (leftRun : Process.Run left) (rightRun : Process.Run right) {n : Nat}
    (hrel : RelUpTo (StepRel.byTicket ticketL ticketR) leftRun rightRun n) :
    leftRun.ticketsUpTo ticketL n = rightRun.ticketsUpTo ticketR n := by
  induction n generalizing leftRun rightRun with
  | zero => rfl
  | succ n ih =>
      rcases hrel with ⟨hHead, hTail⟩
      have hHead' : leftRun.ticket ticketL 0 = rightRun.ticket ticketR 0 := by
        simp only [Process.Run.ticket]; exact hHead
      grind

/-- Matching by local observation equality preserves the packed observation
sequence of the first `n` run steps for the chosen party. -/
theorem observationsUpTo_eq_of_relUpTo_byObservation {Party : Type u}
    [DecidableEq Party] (me : Party)
    {P₁ P₂ : Type v} {left : Process P₁ Party} {right : Process P₂ Party}
    (leftRun : Process.Run left) (rightRun : Process.Run right) {n : Nat}
    (hrel : RelUpTo (StepRel.byObservation me) leftRun rightRun n) :
    observationsUpTo me leftRun n = observationsUpTo me rightRun n := by
  induction n generalizing leftRun rightRun with
  | zero => rfl
  | succ n ih =>
      rcases hrel with ⟨hHead, hTail⟩
      have hHead' :
          Step.obsList me (left.step (leftRun.state 0)) (leftRun.path 0) =
            Step.obsList me (right.step (rightRun.state 0)) (rightRun.path 0) := by
        simpa [StepRel.byObservation] using hHead
      change
        Step.obsList me (left.step (leftRun.state 0)) (leftRun.path 0) ::
            observationsUpTo me leftRun.tail n =
          Step.obsList me (right.step (rightRun.state 0)) (rightRun.path 0) ::
            observationsUpTo me rightRun.tail n
      rw [hHead', ih leftRun.tail rightRun.tail hTail]

end Run

end Process
end Observation
end Concurrent
end Interaction
