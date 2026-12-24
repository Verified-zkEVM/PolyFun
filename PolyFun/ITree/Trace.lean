/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.Control.LTS.Trace
public import PolyFun.ITree.Bisim.Bind

/-! # Finite observations of interaction trees

This file turns an interaction tree `ITree F α` into a labelled transition system. It uses
`Control.LTS.WeakTrace` from `PolyFun/Control/LTS/Trace.lean` to describe the finite observations
of a run. A trace records events with their replies and may end with a return value. Weakly
bisimilar trees have the same traces.

A visible observation is either:

* `ITree.Observation.event a reply`, recording one complete visible interaction: the event
  position and the environment reply that selects its continuation; or
* `ITree.Observation.ret r`, recording the terminal return value `r`.

Silent `ITree.step` nodes are unlabelled. The LTS state is `Option (ITree F α)`: `none` is the
terminal state reached after observing a return. With this policy, finite traces observe replies
and returns, but not the number of silent steps.

## Main definitions

* `ITree.Observation`: a visible observation, an event with its reply or a return.
* `ITree.toLTS`: the labelled transition system of interaction trees.
* `ITree.traces`: the finite visible traces of a tree.

## Main statements

* `ITree.weakBisim_isLTSWeakBisimulation` extends weak bisimulation of trees to the derived LTS
  by relating its terminal state to itself.
* `ITree.traces_eq_of_weakBisim`: weakly bisimilar trees have the same finite traces.
-/

@[expose] public section

universe uFA uFB uα

namespace ITree

variable {F : PFunctor.{uFA, uFB}} {α : Type uα}

/-- A visible ITree observation: a completed event/reply interaction or a
terminal return. -/
inductive Observation (F : PFunctor.{uFA, uFB}) (α : Type uα) : Type (max uFA uFB uα) where
  | event (a : F.A) (reply : F.B a) : Observation F α
  | ret (result : α) : Observation F α

/-- Proof-relevant moves of the ITree transition system. The shape equality
records which destructor case supplies the move. -/
inductive LTSMove (F : PFunctor.{uFA, uFB}) (α : Type uα) :
    Option (ITree F α) → Type (max uFA uFB uα) where
  | step (t : ITree F α) (c : PUnit.{uFB + 1} → ITree F α)
      (head : shape' t = .mk .step c) : LTSMove F α (some t)
  | event (t : ITree F α) (a : F.A) (c : F.B a → ITree F α)
      (head : shape' t = .mk (.query a) c) (reply : F.B a) :
      LTSMove F α (some t)
  | ret (t : ITree F α) (result : α)
      (head : shape' t = .mk (.pure result) PEmpty.elim) :
      LTSMove F α (some t)

namespace LTSMove

/-- State reached by one ITree LTS move. -/
def next : {state : Option (ITree F α)} → LTSMove F α state → Option (ITree F α)
  | _, .step _ c _ => some (c PUnit.unit)
  | _, .event _ _ c _ reply => some (c reply)
  | _, .ret _ _ _ => none

/-- Optional label of one ITree LTS move. -/
def label : {state : Option (ITree F α)} → LTSMove F α state → Option (Observation F α)
  | _, .step _ _ _ => none
  | _, .event _ a _ _ reply => some (.event a reply)
  | _, .ret _ result _ => some (.ret result)

end LTSMove

/-- The labelled transition system derived from an interaction tree.
Silent steps are labelled `none`; completed event/reply interactions and
terminal returns are visible observations. -/
def toLTS (F : PFunctor.{uFA, uFB}) (α : Type uα) : Control.LTS (Observation F α) where
  State := Option (ITree F α)
  Move := LTSMove F α
  next := fun _ move => move.next
  label := fun _ move => move.label

@[simp] theorem LTSMove.next_step (t : ITree F α)
    (c : PUnit.{uFB + 1} → ITree F α) (head : shape' t = .mk .step c) :
    (@LTSMove.next F α _ (.step t c head)) = some (c PUnit.unit) := rfl

@[simp] theorem LTSMove.next_event (t : ITree F α) (a : F.A)
    (c : F.B a → ITree F α) (head : shape' t = .mk (.query a) c)
    (reply : F.B a) :
    (@LTSMove.next F α _ (.event t a c head reply)) = some (c reply) := rfl

@[simp] theorem LTSMove.next_ret (t : ITree F α) (result : α)
    (head : shape' t = .mk (.pure result) PEmpty.elim) :
    (@LTSMove.next F α _ (.ret t result head)) = none := rfl

@[simp] theorem LTSMove.label_step (t : ITree F α)
    (c : PUnit.{uFB + 1} → ITree F α) (head : shape' t = .mk .step c) :
    (@LTSMove.label F α _ (.step t c head)) = none := rfl

@[simp] theorem LTSMove.label_event (t : ITree F α) (a : F.A)
    (c : F.B a → ITree F α) (head : shape' t = .mk (.query a) c)
    (reply : F.B a) :
    (@LTSMove.label F α _ (.event t a c head reply)) =
      some (.event a reply) := rfl

@[simp] theorem LTSMove.label_ret (t : ITree F α) (result : α)
    (head : shape' t = .mk (.pure result) PEmpty.elim) :
    (@LTSMove.label F α _ (.ret t result head)) = some (.ret result) := rfl

/-! ## Primitive transitions -/

theorem toLTS_silentStep_of_step {t : ITree F α}
    (c : PUnit.{uFB + 1} → ITree F α) (head : shape' t = .mk .step c) :
    (toLTS F α).SilentStep (some t) (some (c PUnit.unit)) :=
  ⟨.step t c head, rfl, rfl⟩

theorem toLTS_visibleStep_of_query {t : ITree F α} (a : F.A)
    (c : F.B a → ITree F α) (head : shape' t = .mk (.query a) c)
    (reply : F.B a) :
    (toLTS F α).VisibleStep (some t) (.event a reply) (some (c reply)) :=
  ⟨.event t a c head reply, rfl, rfl⟩

theorem toLTS_visibleStep_of_pure {t : ITree F α} (result : α)
    (head : shape' t = .mk (.pure result) PEmpty.elim) :
    (toLTS F α).VisibleStep (some t) (.ret result) none :=
  ⟨.ret t result head, rfl, rfl⟩

@[simp] theorem toLTS_silentStep_step (t : ITree F α) :
    (toLTS F α).SilentStep (some (step t)) (some t) :=
  toLTS_silentStep_of_step (fun _ => t) (shape'_step t)

@[simp] theorem toLTS_visibleStep_query (a : F.A)
    (k : F.B a → ITree F α) (reply : F.B a) :
    (toLTS F α).VisibleStep (some (query a k)) (.event a reply)
      (some (k reply)) :=
  toLTS_visibleStep_of_query a k (shape'_query a k) reply

@[simp] theorem toLTS_visibleStep_pure (result : α) :
    (toLTS F α).VisibleStep (some (pure (F := F) result)) (.ret result) none :=
  toLTS_visibleStep_of_pure result (shape'_pure result)

/-- ITree τ-stripping embeds into silent closure of the derived LTS. -/
theorem TauSteps.toLTSSilentSteps {t t' : ITree F α} (steps : TauSteps t t') :
    (toLTS F α).SilentSteps (some t) (some t') := by
  induction steps with
  | refl t => exact .refl
  | step c head _ ih =>
      exact Control.LTS.SilentSteps.trans (toLTS F α)
        (toLTS_silentStep_of_step c head).silentSteps ih

/-! ## Weak bisimulation as LTS weak bisimulation -/

/-- Lift ITree weak bisimulation to optional LTS states. -/
def LTSRel : Option (ITree F α) → Option (ITree F α) → Prop
  | none, none => True
  | some t, some s => WeakBisim t s
  | _, _ => False

namespace LTSRel

theorem symm {left right : Option (ITree F α)}
    (h : LTSRel left right) : LTSRel right left :=
  match left, right, h with
  | none, none, _ => trivial
  | some _, some _, h => WeakBisim.symm h

end LTSRel

/-- ITree weak bisimulation is a weak simulation on the derived LTS. -/
theorem weakBisim_isWeakSimulation :
    Control.IsWeakSimulation (toLTS F α) (toLTS F α) LTSRel := by
  rintro (_ | t) (_ | s) hrel _ _ ⟨move, rfl, rfl⟩
  · cases move
  · exact hrel.elim
  · exact hrel.elim
  · cases move with
    | step _ c head =>
        exact ⟨some s, .refl, WeakBisim.tauSteps_weakBisim_left hrel (.one c head)⟩
    | ret _ result head =>
        obtain ⟨t', s', ht', hs', matched⟩ := WeakBisim.dest hrel
        obtain rfl := TauSteps.rigid_of_pure result head ht'
        cases matched with
        | pure observed htMatch hsMatch =>
            cases head.symm.trans htMatch
            exact ⟨none, ⟨some s', none, hs'.toLTSSilentSteps,
              toLTS_visibleStep_of_pure result hsMatch, .refl⟩, trivial⟩
        | query _ _ _ htMatch | tau _ _ htMatch => cases head.symm.trans htMatch
    | event _ a c head reply =>
        obtain ⟨t', s', ht', hs', matched⟩ := WeakBisim.dest hrel
        obtain rfl := TauSteps.rigid_of_query a c head ht'
        cases matched with
        | query observed ct cs htMatch hsMatch hcont =>
            cases head.symm.trans htMatch
            exact ⟨some (cs reply), ⟨some s', some (cs reply), hs'.toLTSSilentSteps,
              toLTS_visibleStep_of_query a cs hsMatch reply, .refl⟩, hcont reply⟩
        | pure _ htMatch | tau _ _ htMatch => cases head.symm.trans htMatch

/-- The lifted relation is a weak bisimulation on the derived LTS. -/
theorem weakBisim_isLTSWeakBisimulation :
    Control.IsWeakBisimulation (toLTS F α) (toLTS F α) LTSRel where
  forward := weakBisim_isWeakSimulation
  backward hrel _ _ transition :=
    let ⟨matched, weakStep, hmatched⟩ := weakBisim_isWeakSimulation (LTSRel.symm hrel) transition
    ⟨matched, weakStep, LTSRel.symm hmatched⟩

/-! ## Finite trace semantics -/

/-- Finite visible traces of an ITree, inherited from its derived LTS. -/
def traces (t : ITree F α) : Set (List (Observation F α)) :=
  (toLTS F α).traces (some t)

private theorem silentSteps_from_none
    {target : Option (ITree F α)}
    (steps : (toLTS F α).SilentSteps none target) : target = none :=
  (Relation.reflTransGen_iff_eq fun _ ⟨move, _, _⟩ => nomatch move).mp steps

private theorem silentSteps_from_pure (result : α)
    {target : Option (ITree F α)}
    (steps : (toLTS F α).SilentSteps (some (pure result)) target) :
    target = some (pure result) := by
  refine (Relation.reflTransGen_iff_eq ?_).mp steps
  rintro _ ⟨move, hlabel, _⟩
  cases move with
  | step _ _ head => rw [shape'_pure] at head; cases head
  | event | ret => cases hlabel

private theorem visibleStep_from_pure (result : α)
    {observation : Observation F α} {target : Option (ITree F α)}
    (step : (toLTS F α).VisibleStep (some (pure result)) observation target) :
    observation = .ret result ∧ target = none := by
  rcases step with ⟨move, hlabel, hnext⟩
  cases move with
  | step => cases hlabel
  | event _ _ _ head => rw [shape'_pure] at head; cases head
  | ret _ observed head =>
      rw [shape'_pure] at head
      cases head
      exact ⟨(Option.some.inj hlabel).symm, hnext.symm⟩

private theorem weakTrace_from_none_aux
    {source : Option (ITree F α)}
    {observations : List (Observation F α)}
    {target : Option (ITree F α)}
    (hsource : source = none)
    (trace : (toLTS F α).WeakTrace source observations target) :
    observations = [] ∧ target = none := by
  rcases trace with _ | ⟨⟨before, after, hpre, ⟨move, _, _⟩, _⟩, _⟩
  · exact ⟨rfl, hsource⟩
  · subst hsource
    obtain rfl := silentSteps_from_none hpre
    cases move

private theorem weakTrace_from_none
    {observations : List (Observation F α)}
    {target : Option (ITree F α)}
    (trace : (toLTS F α).WeakTrace none observations target) :
    observations = [] ∧ target = none :=
  weakTrace_from_none_aux rfl trace

private theorem weakTrace_from_pure_aux (result : α)
    {source : Option (ITree F α)}
    {observations : List (Observation F α)}
    {target : Option (ITree F α)}
    (hsource : source = some (pure result))
    (trace : (toLTS F α).WeakTrace source observations target) :
    observations = [] ∨ observations = [.ret result] := by
  rcases trace with _ | ⟨⟨before, after, hpre, hvis, hpost⟩, tail⟩
  · exact Or.inl rfl
  · subst hsource
    obtain rfl := silentSteps_from_pure result hpre
    obtain ⟨rfl, rfl⟩ := visibleStep_from_pure result hvis
    obtain rfl := silentSteps_from_none hpost
    obtain ⟨rfl, _⟩ := weakTrace_from_none tail
    exact Or.inr rfl

/-- Weakly bisimilar ITrees have exactly the same finite observations. -/
theorem traces_eq_of_weakBisim {t s : ITree F α} (h : WeakBisim t s) :
    traces t = traces s :=
  Control.IsWeakBisimulation.traces_eq weakBisim_isLTSWeakBisimulation h

@[simp] theorem traces_step (t : ITree F α) : traces (step t) = traces t :=
  traces_eq_of_weakBisim (step_weakBisim t)

@[simp] theorem nil_mem_traces (t : ITree F α) : [] ∈ traces t :=
  Control.LTS.nil_mem_traces (toLTS F α) (some t)

/-- A pure return contributes its terminal return observation. -/
theorem ret_mem_traces (result : α) :
    [.ret result] ∈ traces (pure (F := F) result) :=
  ⟨none, .cons (toLTS_visibleStep_pure result).delay.weak (.nil (L := toLTS F α) none)⟩

/-- A completed event/reply interaction can be prepended to every trace of
the selected continuation. -/
theorem event_cons_mem_traces (a : F.A) (k : F.B a → ITree F α)
    (reply : F.B a) {observations : List (Observation F α)}
    (h : observations ∈ traces (k reply)) :
    .event a reply :: observations ∈ traces (query a k) :=
  let ⟨target, tail⟩ := h
  ⟨target, .cons (toLTS_visibleStep_query a k reply).delay.weak tail⟩

/-- Exact finite traces of a pure tree: either the empty prefix or its single
terminal-return observation. -/
@[simp] theorem mem_traces_pure_iff (result : α)
    (observations : List (Observation F α)) :
    observations ∈ traces (pure (F := F) result) ↔
      observations = [] ∨ observations = [.ret result] := by
  refine ⟨fun ⟨_, trace⟩ => weakTrace_from_pure_aux result rfl trace, ?_⟩
  rintro (rfl | rfl)
  · exact nil_mem_traces _
  · exact ret_mem_traces result

end ITree
