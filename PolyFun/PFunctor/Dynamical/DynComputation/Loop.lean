/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Dynamical.DynComputation.Bounded
public import PolyFun.PFunctor.Free.WP

/-!
# Loops of a returning computation

A loop runs a body computation `B : DynComputation p σ (σ ⊕ β)` from a loop state. When the
body returns `Sum.inr value`, the loop returns `value`. When it returns `Sum.inl next`, the loop
makes the call `tick`, ignores its answer, and runs the body again from `next`. The call between two
iterations is a step of the machine, so an iteration whose body makes no call still takes one
round. Interaction trees insert a silent step at the same place (`ITree.iter`); here the step is a
call to a position of `p` that the caller chooses, such as the silent summand of `p + y`.

`DynComputation.Implements.loop` gives the program the loop implements. Any family of free
programs that satisfies the loop's unfolding equation qualifies, so termination is a property of
that family: a list fold or a count down a natural number gives one by structural recursion.

Two lemmas bound the runs of a loop along allowed answers. Suppose a measure on loop states
decreases from each state to every state the body hands back, and every iteration from a state of
an invariant returns within `rounds` calls. Then the loop returns within
`(measure state + 1) * (rounds + 1)` calls (`resolvesInUnder_loop`). Every state the loop reaches is
a state the body reaches from a loop state of the invariant (`exists_of_reachableUnder_loop`).

## Main definitions

* `PFunctor.DynSystem.DynComputation.loop`: run a body until it returns `Sum.inr`, with a call to
  `tick` between iterations.

## Main statements

* `PFunctor.DynSystem.DynComputation.Implements.loop`: the loop implements every family of free
  programs that satisfies the loop's unfolding equation over the body's programs.
* `PFunctor.DynSystem.DynComputation.resolvesInUnder_loop`: a decreasing measure and a bound on
  each iteration bound the loop's rounds.
* `PFunctor.DynSystem.DynComputation.exists_of_reachableUnder_loop`: the loop reaches only states
  that the body reaches from loop states of an invariant.
* `PFunctor.DynSystem.DynComputation.Implements.post_of_reachableUnder`: a machine's returns at
  reachable states satisfy every postcondition of all the allowed returns of the program it
  implements.
-/

@[expose] public section

universe u uA uB uσ uβ

namespace PFunctor.DynSystem.DynComputation

variable {p : PFunctor.{uA, uB}} {σ : Type uσ} {β : Type uβ}

/-! ## The loop machine -/

/-- Run the body `B` from a loop state. A return `Sum.inr value` of the body returns `value`. A
return `Sum.inl next` makes the call `tick`, whose answer is ignored, and runs the body again from
`next`. The state of the loop is the state of the body. -/
@[implicit_reducible]
def loop (tick : p.A) (B : DynComputation.{u} p σ (σ ⊕ β)) : DynComputation.{u} p σ β :=
  ofStep (S := B.State)
    (fun state ↦ Sum.elim
      (Sum.elim (fun next ↦ Sum.inr ⟨tick, fun _ ↦ B.init next⟩) Sum.inl) Sum.inr
      (B.view state))
    B.init

section Loop

variable (tick : p.A) (B : DynComputation.{u} p σ (σ ⊕ β))

@[simp] theorem loop_state : (B.loop tick).State = B.State := rfl

@[simp] theorem loop_init (state : σ) : (B.loop tick).init state = B.init state := rfl

theorem view_loop (state : B.State) :
    (B.loop tick).view state = Sum.elim
      (Sum.elim (fun next ↦ Sum.inr ⟨tick, fun _ ↦ B.init next⟩) Sum.inl) Sum.inr
      (B.view state) :=
  view_ofStep _ _ _

variable {tick B}

/-- A query of the body is a query of the loop, with the same continuation. -/
theorem view_loop_of_query {state : B.State} {position : p.A}
    {next : p.B position → B.State} (h : B.view state = Sum.inr ⟨position, next⟩) :
    (B.loop tick).view state = Sum.inr ⟨position, next⟩ := by
  rw [view_loop, h]; rfl

/-- Where the body hands back the loop state `next`, the loop makes the call `tick` and continues
from the body's initial state at `next` at every answer. -/
theorem view_loop_of_continue {state : B.State} {next : σ}
    (h : B.view state = Sum.inl (Sum.inl next)) :
    (B.loop tick).view state = Sum.inr ⟨tick, fun _ ↦ B.init next⟩ := by
  rw [view_loop, h]; rfl

/-- Where the body returns `Sum.inr value`, the loop returns `value`. -/
theorem view_loop_of_return {state : B.State} {value : β}
    (h : B.view state = Sum.inl (Sum.inr value)) :
    (B.loop tick).view state = Sum.inl value := by
  rw [view_loop, h]; rfl

/-- A query of the loop is a query of the body, or the call `tick` where the body hands back a loop
state. -/
theorem view_eq_of_loop_view_eq_query {state : B.State} {position : p.A}
    {next : p.B position → B.State}
    (h : (B.loop tick).view state = Sum.inr ⟨position, next⟩) :
    B.view state = Sum.inr ⟨position, next⟩ ∨
      ∃ following, B.view state = Sum.inl (Sum.inl following) ∧ position = tick ∧
        ∀ direction, next direction = B.init following := by
  rcases hview : B.view state with (following | value) | ⟨position', next'⟩
  · rw [view_loop_of_continue hview] at h
    obtain ⟨rfl, hnext⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact .inr ⟨following, rfl, rfl, fun direction ↦ (congrFun (eq_of_heq hnext) direction).symm⟩
  · rw [view_loop_of_return hview] at h
    cases h
  · rw [view_loop_of_query hview] at h
    exact .inl (congrArg Sum.inr (Sum.inr.inj h))

end Loop

/-! ## The program a loop implements -/

/-- Let `B` implement `body`. The loop implements every family `program` that satisfies the loop's
unfolding equation: from a loop state, run `body`, and at `Sum.inl next` make the call `tick` and
continue with `program next`, while at `Sum.inr value` return `value`. A family of free programs
is well founded, so such a family exists only when the loop terminates along every branch. -/
theorem Implements.loop (tick : p.A) {B : DynComputation.{u} p σ (σ ⊕ β)}
    {body : σ → FreeM p (σ ⊕ β)} {program : σ → FreeM p β} (hB : B.Implements body)
    (hprogram : ∀ state, program state = (body state).bind
      (Sum.elim (fun next ↦ (FreeM.lift tick).bind fun _ ↦ program next) FreeM.pure)) :
    (B.loop tick).Implements program := by
  intro input
  apply Resumption.bisim (fun left right ↦ ∃ (state : B.State) (residual : FreeM p (σ ⊕ β)),
      B.toDynSystem.behavior state = FreeM.toResumption residual ∧
      left = (B.loop tick).toDynSystem.behavior state ∧
      right = FreeM.toResumption (residual.bind
        (Sum.elim (fun next ↦ (FreeM.lift tick).bind fun _ ↦ program next) FreeM.pure)))
  · rintro left right ⟨state, residual, hsem, rfl, rfl⟩
    cases residual with
    | pure result =>
        have hview := B.view_eq_inl_of_behavior_eq_toResumption_pure hsem
        cases result with
        | inl next =>
            refine .query tick (fun _ ↦ (B.loop tick).toDynSystem.behavior (B.init next))
              (fun _ ↦ FreeM.toResumption (program next)) ?_ ?_
              fun _ ↦ ⟨B.init next, body next, hB next, rfl, congrArg _ (hprogram next)⟩
            · rw [dest_behavior_view, view_loop_of_continue hview]; rfl
            · exact FreeM.dest_toResumption_lift_bind tick fun _ ↦ program next
        | inr value =>
            exact .pure value (by rw [dest_behavior_view, view_loop_of_return hview]; rfl) rfl
    | liftBind position next =>
        obtain ⟨successor, hview, hnext⟩ :=
          B.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hsem
        refine .query position
          (fun direction ↦ (B.loop tick).toDynSystem.behavior (successor direction))
          (fun direction ↦ FreeM.toResumption ((next direction).bind
            (Sum.elim (fun next ↦ (FreeM.lift tick).bind fun _ ↦ program next) FreeM.pure)))
          ?_ ?_ fun direction ↦ ⟨successor direction, next direction, hnext direction, rfl, rfl⟩
        · rw [dest_behavior_view, view_loop_of_query hview]; rfl
        · exact FreeM.dest_toResumption_liftBind position _
  · exact ⟨B.init input, body input, hB input, rfl, congrArg _ (hprogram input)⟩

/-! ## Returns along allowed answers -/

/-- Let `M` implement `program`. A value that `M` returns at a state it reaches from the initial
state of `input` along allowed answers satisfies every postcondition that holds of all the returns
of `program input` along those answers. This turns a statement about a program's returns into one
about the machine's reachable states, such as the hypotheses of `resolvesInUnder_loop`. -/
theorem Implements.post_of_reachableUnder {α : Type*} {M : DynComputation.{u} p α β}
    {program : α → FreeM p β} (h : M.Implements program)
    {allows : ∀ position, p.B position → Prop} {post : β → Prop} {input : α}
    (hpost : FreeM.wpFold (OpSpec.demonicUnder allows) (program input) post)
    {reached : M.State} {value : β} (hreach : M.ReachableUnder allows (M.init input) reached)
    (hview : M.view reached = Sum.inl value) : post value := by
  suffices ∀ source target, M.ReachableUnder allows source target →
      ∀ residual : FreeM p β, M.toDynSystem.behavior source = FreeM.toResumption residual →
        FreeM.wpFold (OpSpec.demonicUnder allows) residual post →
          M.view target = Sum.inl value → post value from
    this _ _ hreach _ (h input) hpost hview
  intro source target hreach
  induction hreach with
  | refl =>
      intro residual hsem hpost hview
      cases residual with
      | pure result =>
          rw [M.view_eq_inl_of_behavior_eq_toResumption_pure hsem] at hview
          cases hview
          exact hpost
      | liftBind position rest =>
          obtain ⟨_, hquery, -⟩ := M.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hsem
          rw [hquery] at hview
          cases hview
  | step hquery direction hallows _ ih =>
      intro residual hsem hpost hview
      cases residual with
      | pure result =>
          rw [M.view_eq_inl_of_behavior_eq_toResumption_pure hsem] at hquery
          cases hquery
      | liftBind position rest =>
          obtain ⟨successor, hquery', hrest⟩ :=
            M.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hsem
          rw [hquery'] at hquery
          obtain ⟨rfl, hsuccessor⟩ := Sigma.mk.inj (Sum.inr.inj hquery)
          cases eq_of_heq hsuccessor
          exact ih (rest direction) (hrest direction) (hpost direction hallows) hview

/-! ## Allowed runs of a loop -/

section Runs

variable {tick : p.A} {B : DynComputation.{u} p σ (σ ⊕ β)}
  {allows : ∀ position, p.B position → Prop}

/-- An iteration that returns within `rounds` calls lets the loop return within `rounds + 1 + rest`
calls, when the loop returns within `rest` calls from every loop state that the iteration hands
back. -/
private theorem resolvesInUnder_loop_of_resolvesInUnder (rest : ℕ) :
    ∀ (rounds : ℕ) (state : B.State), B.ResolvesInUnder allows rounds state →
      (∀ target next, B.ReachableUnder allows state target →
        B.view target = Sum.inl (Sum.inl next) →
          (B.loop tick).ResolvesInUnder allows rest (B.init next)) →
      (B.loop tick).ResolvesInUnder allows (rounds + 1 + rest) state := by
  intro rounds
  induction rounds with
  | zero =>
      intro state hres hrest
      obtain ⟨result, hview⟩ := (B.resolvesInUnder_zero allows state).mp hres
      rcases result with next | value
      · rw [show 0 + 1 + rest = rest + 1 by omega,
          (B.loop tick).resolvesInUnder_query_succ_iff allows rest state tick _
            (view_loop_of_continue hview)]
        exact fun _ _ ↦ hrest state next (.refl _) hview
      · exact (B.loop tick).resolvesInUnder_return allows _ state value (view_loop_of_return hview)
  | succ rounds ih =>
      intro state hres hrest
      rcases hview : B.view state with (next | value) | ⟨position, successor⟩
      · rw [show rounds + 1 + 1 + rest = (rounds + 1 + rest) + 1 by omega,
          (B.loop tick).resolvesInUnder_query_succ_iff allows _ state tick _
            (view_loop_of_continue hview)]
        exact fun _ _ ↦ (hrest state next (.refl _) hview).mono (by omega)
      · exact (B.loop tick).resolvesInUnder_return allows _ state value (view_loop_of_return hview)
      · rw [B.resolvesInUnder_query_succ_iff allows rounds state position successor hview] at hres
        rw [show rounds + 1 + 1 + rest = (rounds + 1 + rest) + 1 by omega,
          (B.loop tick).resolvesInUnder_query_succ_iff allows _ state position successor
            (view_loop_of_query hview)]
        exact fun direction hallows ↦ ih (successor direction) (hres direction hallows)
          fun target next hreach hnext ↦
            hrest target next (.step hview direction hallows hreach) hnext

/-- **Rounds of a loop.** Let `invariant` hold of a loop state, and let every iteration from a
loop state of `invariant` return within `rounds` calls along allowed answers and hand back only
loop states of `invariant` of smaller `measure`. Then the loop returns within
`(measure state + 1) * (rounds + 1)` calls: at most `measure state + 1` iterations, each followed by
at most one call to `tick`. -/
theorem resolvesInUnder_loop (invariant : σ → Prop) (measure : σ → ℕ) (rounds : ℕ)
    (hres : ∀ state, invariant state → B.ResolvesInUnder allows rounds (B.init state))
    (hstep : ∀ state target next, invariant state →
      B.ReachableUnder allows (B.init state) target → B.view target = Sum.inl (Sum.inl next) →
        invariant next ∧ measure next < measure state)
    {state : σ} (hstate : invariant state) :
    (B.loop tick).ResolvesInUnder allows ((measure state + 1) * (rounds + 1)) (B.init state) := by
  induction hm : measure state using Nat.strong_induction_on generalizing state with
  | _ n ih =>
      subst hm
      have h := resolvesInUnder_loop_of_resolvesInUnder (tick := tick)
        (measure state * (rounds + 1)) rounds (B.init state) (hres state hstate)
        fun target next hreach hview ↦ by
          obtain ⟨hnext, hlt⟩ := hstep state target next hstate hreach hview
          exact (ih (measure next) hlt hnext rfl).mono (Nat.mul_le_mul_right _ hlt)
      exact h.mono (by rw [Nat.succ_mul]; omega)

/-- **States a loop reaches.** Let `invariant` hold of a loop state and of every loop state that an
iteration from a loop state of `invariant` hands back along allowed answers. Every state that the
loop reaches from the start of that loop state is a state that the body reaches from the start of
some loop state of `invariant`. -/
theorem exists_of_reachableUnder_loop (invariant : σ → Prop)
    (hstep : ∀ state target next, invariant state →
      B.ReachableUnder allows (B.init state) target → B.view target = Sum.inl (Sum.inl next) →
        invariant next)
    {state : σ} (hstate : invariant state) {target : B.State}
    (h : (B.loop tick).ReachableUnder allows (B.init state) target) :
    ∃ start, invariant start ∧ B.ReachableUnder allows (B.init start) target := by
  suffices ∀ source target : (B.loop tick).State,
      (B.loop tick).ReachableUnder allows source target →
        ∀ start, invariant start → B.ReachableUnder allows (B.init start) source →
          ∃ start, invariant start ∧ B.ReachableUnder allows (B.init start) target from
    this _ _ h state hstate (.refl _)
  intro source target h
  induction h with
  | refl => exact fun start hstart hreach ↦ ⟨start, hstart, hreach⟩
  | step hview direction hallows _ ih =>
      intro start hstart hreach
      rcases view_eq_of_loop_view_eq_query hview with hbody | ⟨following, hbody, rfl, hnext⟩
      · exact ih start hstart (hreach.tail hbody direction hallows)
      · exact ih following (hstep start _ following hstart hreach hbody)
          (by rw [hnext direction]; exact .refl _)

end Runs

end PFunctor.DynSystem.DynComputation
